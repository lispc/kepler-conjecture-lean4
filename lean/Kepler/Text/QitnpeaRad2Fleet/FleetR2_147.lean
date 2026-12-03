/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_147 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2352 -/

def L2352Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2352Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2352Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2352Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2352Cert : NLICert6 := mkRad2Cert L2352Lo L2352Hi L2352Cq L2352Wq

def L2352W : Fin 6 → PInt := rad2W L2352Cert

theorem L2352W_le : ∀ i, (L2352Cert.wq i).toQ ≤ (L2352W i).toQ := rad2W_le _

theorem L2352W_nonneg : ∀ i, 0 ≤ (L2352Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2352Wq i).toQ := by fin_cases i <;> norm_num [L2352Wq, QR.toQ]
  exact h

theorem L2352Shape : L2352Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2352Hlo : ∀ i, ((L2352Lo i).toQ : ℝ) ≤ ((L2352Cq i).toQ : ℝ) := by
  intro i
  have h : (L2352Lo i).toQ ≤ (L2352Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2352Hhi : ∀ i, ((L2352Cq i).toQ : ℝ) ≤ ((L2352Hi i).toQ : ℝ) := by
  intro i
  have h : (L2352Cq i).toQ ≤ (L2352Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2352Hwlo : ∀ i, ((L2352Cq i).toQ : ℝ) - ((L2352Lo i).toQ : ℝ) ≤ ((L2352Wq i).toQ : ℝ) := by
  intro i
  have h : (L2352Cq i).toQ - (L2352Lo i).toQ ≤ (L2352Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2352Hwhi : ∀ i, ((L2352Hi i).toQ : ℝ) - ((L2352Cq i).toQ : ℝ) ≤ ((L2352Wq i).toQ : ℝ) := by
  intro i
  have h : (L2352Hi i).toQ - (L2352Cq i).toQ ≤ (L2352Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2352Ctx : NLCtx L2352Cert :=
  mkCtx L2352Cert L2352Hlo L2352Hhi L2352Hwlo L2352Hwhi

/-- **The packed terminal accepts `L2352`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2352Term : pCheckTerm L2352W L2352Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2352TermPos : ∀ x ∈ L2352Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2352Ctx) L2352W_le L2352W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2352Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2352Shape pshapes_len)
    L2352Shape hpos hfoldPS L2352Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2352Bank {x : Fin 6 → ℝ} (hx : x ∈ L2352Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2352TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2353 -/

def L2353Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2353Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2353Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2353Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2353Cert : NLICert6 := mkRad2Cert L2353Lo L2353Hi L2353Cq L2353Wq

def L2353W : Fin 6 → PInt := rad2W L2353Cert

theorem L2353W_le : ∀ i, (L2353Cert.wq i).toQ ≤ (L2353W i).toQ := rad2W_le _

theorem L2353W_nonneg : ∀ i, 0 ≤ (L2353Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2353Wq i).toQ := by fin_cases i <;> norm_num [L2353Wq, QR.toQ]
  exact h

theorem L2353Shape : L2353Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2353Hlo : ∀ i, ((L2353Lo i).toQ : ℝ) ≤ ((L2353Cq i).toQ : ℝ) := by
  intro i
  have h : (L2353Lo i).toQ ≤ (L2353Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2353Hhi : ∀ i, ((L2353Cq i).toQ : ℝ) ≤ ((L2353Hi i).toQ : ℝ) := by
  intro i
  have h : (L2353Cq i).toQ ≤ (L2353Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2353Hwlo : ∀ i, ((L2353Cq i).toQ : ℝ) - ((L2353Lo i).toQ : ℝ) ≤ ((L2353Wq i).toQ : ℝ) := by
  intro i
  have h : (L2353Cq i).toQ - (L2353Lo i).toQ ≤ (L2353Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2353Hwhi : ∀ i, ((L2353Hi i).toQ : ℝ) - ((L2353Cq i).toQ : ℝ) ≤ ((L2353Wq i).toQ : ℝ) := by
  intro i
  have h : (L2353Hi i).toQ - (L2353Cq i).toQ ≤ (L2353Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2353Ctx : NLCtx L2353Cert :=
  mkCtx L2353Cert L2353Hlo L2353Hhi L2353Hwlo L2353Hwhi

/-- **The packed terminal accepts `L2353`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2353Term : pCheckTerm L2353W L2353Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2353TermPos : ∀ x ∈ L2353Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2353Ctx) L2353W_le L2353W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2353Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2353Shape pshapes_len)
    L2353Shape hpos hfoldPS L2353Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2353Bank {x : Fin 6 → ℝ} (hx : x ∈ L2353Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2353TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2354 -/

def L2354Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2354Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2354Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2354Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2354Cert : NLICert6 := mkRad2Cert L2354Lo L2354Hi L2354Cq L2354Wq

def L2354W : Fin 6 → PInt := rad2W L2354Cert

theorem L2354W_le : ∀ i, (L2354Cert.wq i).toQ ≤ (L2354W i).toQ := rad2W_le _

theorem L2354W_nonneg : ∀ i, 0 ≤ (L2354Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2354Wq i).toQ := by fin_cases i <;> norm_num [L2354Wq, QR.toQ]
  exact h

theorem L2354Shape : L2354Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2354Hlo : ∀ i, ((L2354Lo i).toQ : ℝ) ≤ ((L2354Cq i).toQ : ℝ) := by
  intro i
  have h : (L2354Lo i).toQ ≤ (L2354Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2354Hhi : ∀ i, ((L2354Cq i).toQ : ℝ) ≤ ((L2354Hi i).toQ : ℝ) := by
  intro i
  have h : (L2354Cq i).toQ ≤ (L2354Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2354Hwlo : ∀ i, ((L2354Cq i).toQ : ℝ) - ((L2354Lo i).toQ : ℝ) ≤ ((L2354Wq i).toQ : ℝ) := by
  intro i
  have h : (L2354Cq i).toQ - (L2354Lo i).toQ ≤ (L2354Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2354Hwhi : ∀ i, ((L2354Hi i).toQ : ℝ) - ((L2354Cq i).toQ : ℝ) ≤ ((L2354Wq i).toQ : ℝ) := by
  intro i
  have h : (L2354Hi i).toQ - (L2354Cq i).toQ ≤ (L2354Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2354Ctx : NLCtx L2354Cert :=
  mkCtx L2354Cert L2354Hlo L2354Hhi L2354Hwlo L2354Hwhi

/-- **The packed terminal accepts `L2354`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2354Term : pCheckTerm L2354W L2354Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2354TermPos : ∀ x ∈ L2354Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2354Ctx) L2354W_le L2354W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2354Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2354Shape pshapes_len)
    L2354Shape hpos hfoldPS L2354Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2354Bank {x : Fin 6 → ℝ} (hx : x ∈ L2354Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2354TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2355 -/

def L2355Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2355Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2355Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2355Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2355Cert : NLICert6 := mkRad2Cert L2355Lo L2355Hi L2355Cq L2355Wq

def L2355W : Fin 6 → PInt := rad2W L2355Cert

theorem L2355W_le : ∀ i, (L2355Cert.wq i).toQ ≤ (L2355W i).toQ := rad2W_le _

theorem L2355W_nonneg : ∀ i, 0 ≤ (L2355Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2355Wq i).toQ := by fin_cases i <;> norm_num [L2355Wq, QR.toQ]
  exact h

theorem L2355Shape : L2355Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2355Hlo : ∀ i, ((L2355Lo i).toQ : ℝ) ≤ ((L2355Cq i).toQ : ℝ) := by
  intro i
  have h : (L2355Lo i).toQ ≤ (L2355Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2355Hhi : ∀ i, ((L2355Cq i).toQ : ℝ) ≤ ((L2355Hi i).toQ : ℝ) := by
  intro i
  have h : (L2355Cq i).toQ ≤ (L2355Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2355Hwlo : ∀ i, ((L2355Cq i).toQ : ℝ) - ((L2355Lo i).toQ : ℝ) ≤ ((L2355Wq i).toQ : ℝ) := by
  intro i
  have h : (L2355Cq i).toQ - (L2355Lo i).toQ ≤ (L2355Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2355Hwhi : ∀ i, ((L2355Hi i).toQ : ℝ) - ((L2355Cq i).toQ : ℝ) ≤ ((L2355Wq i).toQ : ℝ) := by
  intro i
  have h : (L2355Hi i).toQ - (L2355Cq i).toQ ≤ (L2355Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2355Ctx : NLCtx L2355Cert :=
  mkCtx L2355Cert L2355Hlo L2355Hhi L2355Hwlo L2355Hwhi

/-- **The packed terminal accepts `L2355`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2355Term : pCheckTerm L2355W L2355Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2355TermPos : ∀ x ∈ L2355Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2355Ctx) L2355W_le L2355W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2355Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2355Shape pshapes_len)
    L2355Shape hpos hfoldPS L2355Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2355Bank {x : Fin 6 → ℝ} (hx : x ∈ L2355Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2355TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2356 -/

def L2356Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2356Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2356Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2356Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2356Cert : NLICert6 := mkRad2Cert L2356Lo L2356Hi L2356Cq L2356Wq

def L2356W : Fin 6 → PInt := rad2W L2356Cert

theorem L2356W_le : ∀ i, (L2356Cert.wq i).toQ ≤ (L2356W i).toQ := rad2W_le _

theorem L2356W_nonneg : ∀ i, 0 ≤ (L2356Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2356Wq i).toQ := by fin_cases i <;> norm_num [L2356Wq, QR.toQ]
  exact h

theorem L2356Shape : L2356Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2356Hlo : ∀ i, ((L2356Lo i).toQ : ℝ) ≤ ((L2356Cq i).toQ : ℝ) := by
  intro i
  have h : (L2356Lo i).toQ ≤ (L2356Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2356Hhi : ∀ i, ((L2356Cq i).toQ : ℝ) ≤ ((L2356Hi i).toQ : ℝ) := by
  intro i
  have h : (L2356Cq i).toQ ≤ (L2356Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2356Hwlo : ∀ i, ((L2356Cq i).toQ : ℝ) - ((L2356Lo i).toQ : ℝ) ≤ ((L2356Wq i).toQ : ℝ) := by
  intro i
  have h : (L2356Cq i).toQ - (L2356Lo i).toQ ≤ (L2356Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2356Hwhi : ∀ i, ((L2356Hi i).toQ : ℝ) - ((L2356Cq i).toQ : ℝ) ≤ ((L2356Wq i).toQ : ℝ) := by
  intro i
  have h : (L2356Hi i).toQ - (L2356Cq i).toQ ≤ (L2356Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2356Ctx : NLCtx L2356Cert :=
  mkCtx L2356Cert L2356Hlo L2356Hhi L2356Hwlo L2356Hwhi

/-- **The packed terminal accepts `L2356`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2356Term : pCheckTerm L2356W L2356Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2356TermPos : ∀ x ∈ L2356Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2356Ctx) L2356W_le L2356W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2356Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2356Shape pshapes_len)
    L2356Shape hpos hfoldPS L2356Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2356Bank {x : Fin 6 → ℝ} (hx : x ∈ L2356Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2356TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2357 -/

def L2357Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2357Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2357Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2357Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2357Cert : NLICert6 := mkRad2Cert L2357Lo L2357Hi L2357Cq L2357Wq

def L2357W : Fin 6 → PInt := rad2W L2357Cert

theorem L2357W_le : ∀ i, (L2357Cert.wq i).toQ ≤ (L2357W i).toQ := rad2W_le _

theorem L2357W_nonneg : ∀ i, 0 ≤ (L2357Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2357Wq i).toQ := by fin_cases i <;> norm_num [L2357Wq, QR.toQ]
  exact h

theorem L2357Shape : L2357Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2357Hlo : ∀ i, ((L2357Lo i).toQ : ℝ) ≤ ((L2357Cq i).toQ : ℝ) := by
  intro i
  have h : (L2357Lo i).toQ ≤ (L2357Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2357Hhi : ∀ i, ((L2357Cq i).toQ : ℝ) ≤ ((L2357Hi i).toQ : ℝ) := by
  intro i
  have h : (L2357Cq i).toQ ≤ (L2357Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2357Hwlo : ∀ i, ((L2357Cq i).toQ : ℝ) - ((L2357Lo i).toQ : ℝ) ≤ ((L2357Wq i).toQ : ℝ) := by
  intro i
  have h : (L2357Cq i).toQ - (L2357Lo i).toQ ≤ (L2357Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2357Hwhi : ∀ i, ((L2357Hi i).toQ : ℝ) - ((L2357Cq i).toQ : ℝ) ≤ ((L2357Wq i).toQ : ℝ) := by
  intro i
  have h : (L2357Hi i).toQ - (L2357Cq i).toQ ≤ (L2357Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2357Ctx : NLCtx L2357Cert :=
  mkCtx L2357Cert L2357Hlo L2357Hhi L2357Hwlo L2357Hwhi

/-- **The packed terminal accepts `L2357`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2357Term : pCheckTerm L2357W L2357Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2357TermPos : ∀ x ∈ L2357Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2357Ctx) L2357W_le L2357W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2357Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2357Shape pshapes_len)
    L2357Shape hpos hfoldPS L2357Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2357Bank {x : Fin 6 → ℝ} (hx : x ∈ L2357Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2357TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2358 -/

def L2358Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2358Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2358Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2358Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2358Cert : NLICert6 := mkRad2Cert L2358Lo L2358Hi L2358Cq L2358Wq

def L2358W : Fin 6 → PInt := rad2W L2358Cert

theorem L2358W_le : ∀ i, (L2358Cert.wq i).toQ ≤ (L2358W i).toQ := rad2W_le _

theorem L2358W_nonneg : ∀ i, 0 ≤ (L2358Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2358Wq i).toQ := by fin_cases i <;> norm_num [L2358Wq, QR.toQ]
  exact h

theorem L2358Shape : L2358Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2358Hlo : ∀ i, ((L2358Lo i).toQ : ℝ) ≤ ((L2358Cq i).toQ : ℝ) := by
  intro i
  have h : (L2358Lo i).toQ ≤ (L2358Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2358Hhi : ∀ i, ((L2358Cq i).toQ : ℝ) ≤ ((L2358Hi i).toQ : ℝ) := by
  intro i
  have h : (L2358Cq i).toQ ≤ (L2358Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2358Hwlo : ∀ i, ((L2358Cq i).toQ : ℝ) - ((L2358Lo i).toQ : ℝ) ≤ ((L2358Wq i).toQ : ℝ) := by
  intro i
  have h : (L2358Cq i).toQ - (L2358Lo i).toQ ≤ (L2358Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2358Hwhi : ∀ i, ((L2358Hi i).toQ : ℝ) - ((L2358Cq i).toQ : ℝ) ≤ ((L2358Wq i).toQ : ℝ) := by
  intro i
  have h : (L2358Hi i).toQ - (L2358Cq i).toQ ≤ (L2358Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2358Ctx : NLCtx L2358Cert :=
  mkCtx L2358Cert L2358Hlo L2358Hhi L2358Hwlo L2358Hwhi

/-- **The packed terminal accepts `L2358`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2358Term : pCheckTerm L2358W L2358Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2358TermPos : ∀ x ∈ L2358Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2358Ctx) L2358W_le L2358W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2358Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2358Shape pshapes_len)
    L2358Shape hpos hfoldPS L2358Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2358Bank {x : Fin 6 → ℝ} (hx : x ∈ L2358Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2358TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2359 -/

def L2359Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2359Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2359Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2359Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2359Cert : NLICert6 := mkRad2Cert L2359Lo L2359Hi L2359Cq L2359Wq

def L2359W : Fin 6 → PInt := rad2W L2359Cert

theorem L2359W_le : ∀ i, (L2359Cert.wq i).toQ ≤ (L2359W i).toQ := rad2W_le _

theorem L2359W_nonneg : ∀ i, 0 ≤ (L2359Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2359Wq i).toQ := by fin_cases i <;> norm_num [L2359Wq, QR.toQ]
  exact h

theorem L2359Shape : L2359Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2359Hlo : ∀ i, ((L2359Lo i).toQ : ℝ) ≤ ((L2359Cq i).toQ : ℝ) := by
  intro i
  have h : (L2359Lo i).toQ ≤ (L2359Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2359Hhi : ∀ i, ((L2359Cq i).toQ : ℝ) ≤ ((L2359Hi i).toQ : ℝ) := by
  intro i
  have h : (L2359Cq i).toQ ≤ (L2359Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2359Hwlo : ∀ i, ((L2359Cq i).toQ : ℝ) - ((L2359Lo i).toQ : ℝ) ≤ ((L2359Wq i).toQ : ℝ) := by
  intro i
  have h : (L2359Cq i).toQ - (L2359Lo i).toQ ≤ (L2359Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2359Hwhi : ∀ i, ((L2359Hi i).toQ : ℝ) - ((L2359Cq i).toQ : ℝ) ≤ ((L2359Wq i).toQ : ℝ) := by
  intro i
  have h : (L2359Hi i).toQ - (L2359Cq i).toQ ≤ (L2359Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2359Ctx : NLCtx L2359Cert :=
  mkCtx L2359Cert L2359Hlo L2359Hhi L2359Hwlo L2359Hwhi

/-- **The packed terminal accepts `L2359`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2359Term : pCheckTerm L2359W L2359Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2359TermPos : ∀ x ∈ L2359Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2359Ctx) L2359W_le L2359W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2359Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2359Shape pshapes_len)
    L2359Shape hpos hfoldPS L2359Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2359Bank {x : Fin 6 → ℝ} (hx : x ∈ L2359Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2359TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2360 -/

def L2360Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2360Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2360Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2360Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2360Cert : NLICert6 := mkRad2Cert L2360Lo L2360Hi L2360Cq L2360Wq

def L2360W : Fin 6 → PInt := rad2W L2360Cert

theorem L2360W_le : ∀ i, (L2360Cert.wq i).toQ ≤ (L2360W i).toQ := rad2W_le _

theorem L2360W_nonneg : ∀ i, 0 ≤ (L2360Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2360Wq i).toQ := by fin_cases i <;> norm_num [L2360Wq, QR.toQ]
  exact h

theorem L2360Shape : L2360Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2360Hlo : ∀ i, ((L2360Lo i).toQ : ℝ) ≤ ((L2360Cq i).toQ : ℝ) := by
  intro i
  have h : (L2360Lo i).toQ ≤ (L2360Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2360Hhi : ∀ i, ((L2360Cq i).toQ : ℝ) ≤ ((L2360Hi i).toQ : ℝ) := by
  intro i
  have h : (L2360Cq i).toQ ≤ (L2360Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2360Hwlo : ∀ i, ((L2360Cq i).toQ : ℝ) - ((L2360Lo i).toQ : ℝ) ≤ ((L2360Wq i).toQ : ℝ) := by
  intro i
  have h : (L2360Cq i).toQ - (L2360Lo i).toQ ≤ (L2360Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2360Hwhi : ∀ i, ((L2360Hi i).toQ : ℝ) - ((L2360Cq i).toQ : ℝ) ≤ ((L2360Wq i).toQ : ℝ) := by
  intro i
  have h : (L2360Hi i).toQ - (L2360Cq i).toQ ≤ (L2360Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2360Ctx : NLCtx L2360Cert :=
  mkCtx L2360Cert L2360Hlo L2360Hhi L2360Hwlo L2360Hwhi

/-- **The packed terminal accepts `L2360`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2360Term : pCheckTerm L2360W L2360Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2360TermPos : ∀ x ∈ L2360Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2360Ctx) L2360W_le L2360W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2360Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2360Shape pshapes_len)
    L2360Shape hpos hfoldPS L2360Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2360Bank {x : Fin 6 → ℝ} (hx : x ∈ L2360Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2360TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2361 -/

def L2361Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2361Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2361Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2361Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2361Cert : NLICert6 := mkRad2Cert L2361Lo L2361Hi L2361Cq L2361Wq

def L2361W : Fin 6 → PInt := rad2W L2361Cert

theorem L2361W_le : ∀ i, (L2361Cert.wq i).toQ ≤ (L2361W i).toQ := rad2W_le _

theorem L2361W_nonneg : ∀ i, 0 ≤ (L2361Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2361Wq i).toQ := by fin_cases i <;> norm_num [L2361Wq, QR.toQ]
  exact h

theorem L2361Shape : L2361Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2361Hlo : ∀ i, ((L2361Lo i).toQ : ℝ) ≤ ((L2361Cq i).toQ : ℝ) := by
  intro i
  have h : (L2361Lo i).toQ ≤ (L2361Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2361Hhi : ∀ i, ((L2361Cq i).toQ : ℝ) ≤ ((L2361Hi i).toQ : ℝ) := by
  intro i
  have h : (L2361Cq i).toQ ≤ (L2361Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2361Hwlo : ∀ i, ((L2361Cq i).toQ : ℝ) - ((L2361Lo i).toQ : ℝ) ≤ ((L2361Wq i).toQ : ℝ) := by
  intro i
  have h : (L2361Cq i).toQ - (L2361Lo i).toQ ≤ (L2361Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2361Hwhi : ∀ i, ((L2361Hi i).toQ : ℝ) - ((L2361Cq i).toQ : ℝ) ≤ ((L2361Wq i).toQ : ℝ) := by
  intro i
  have h : (L2361Hi i).toQ - (L2361Cq i).toQ ≤ (L2361Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2361Ctx : NLCtx L2361Cert :=
  mkCtx L2361Cert L2361Hlo L2361Hhi L2361Hwlo L2361Hwhi

/-- **The packed terminal accepts `L2361`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2361Term : pCheckTerm L2361W L2361Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2361TermPos : ∀ x ∈ L2361Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2361Ctx) L2361W_le L2361W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2361Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2361Shape pshapes_len)
    L2361Shape hpos hfoldPS L2361Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2361Bank {x : Fin 6 → ℝ} (hx : x ∈ L2361Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2361TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2362 -/

def L2362Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2362Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2362Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2362Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2362Cert : NLICert6 := mkRad2Cert L2362Lo L2362Hi L2362Cq L2362Wq

def L2362W : Fin 6 → PInt := rad2W L2362Cert

theorem L2362W_le : ∀ i, (L2362Cert.wq i).toQ ≤ (L2362W i).toQ := rad2W_le _

theorem L2362W_nonneg : ∀ i, 0 ≤ (L2362Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2362Wq i).toQ := by fin_cases i <;> norm_num [L2362Wq, QR.toQ]
  exact h

theorem L2362Shape : L2362Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2362Hlo : ∀ i, ((L2362Lo i).toQ : ℝ) ≤ ((L2362Cq i).toQ : ℝ) := by
  intro i
  have h : (L2362Lo i).toQ ≤ (L2362Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2362Hhi : ∀ i, ((L2362Cq i).toQ : ℝ) ≤ ((L2362Hi i).toQ : ℝ) := by
  intro i
  have h : (L2362Cq i).toQ ≤ (L2362Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2362Hwlo : ∀ i, ((L2362Cq i).toQ : ℝ) - ((L2362Lo i).toQ : ℝ) ≤ ((L2362Wq i).toQ : ℝ) := by
  intro i
  have h : (L2362Cq i).toQ - (L2362Lo i).toQ ≤ (L2362Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2362Hwhi : ∀ i, ((L2362Hi i).toQ : ℝ) - ((L2362Cq i).toQ : ℝ) ≤ ((L2362Wq i).toQ : ℝ) := by
  intro i
  have h : (L2362Hi i).toQ - (L2362Cq i).toQ ≤ (L2362Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2362Ctx : NLCtx L2362Cert :=
  mkCtx L2362Cert L2362Hlo L2362Hhi L2362Hwlo L2362Hwhi

/-- **The packed terminal accepts `L2362`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2362Term : pCheckTerm L2362W L2362Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2362TermPos : ∀ x ∈ L2362Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2362Ctx) L2362W_le L2362W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2362Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2362Shape pshapes_len)
    L2362Shape hpos hfoldPS L2362Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2362Bank {x : Fin 6 → ℝ} (hx : x ∈ L2362Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2362TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2363 -/

def L2363Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2363Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2363Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2363Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2363Cert : NLICert6 := mkRad2Cert L2363Lo L2363Hi L2363Cq L2363Wq

def L2363W : Fin 6 → PInt := rad2W L2363Cert

theorem L2363W_le : ∀ i, (L2363Cert.wq i).toQ ≤ (L2363W i).toQ := rad2W_le _

theorem L2363W_nonneg : ∀ i, 0 ≤ (L2363Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2363Wq i).toQ := by fin_cases i <;> norm_num [L2363Wq, QR.toQ]
  exact h

theorem L2363Shape : L2363Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2363Hlo : ∀ i, ((L2363Lo i).toQ : ℝ) ≤ ((L2363Cq i).toQ : ℝ) := by
  intro i
  have h : (L2363Lo i).toQ ≤ (L2363Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2363Hhi : ∀ i, ((L2363Cq i).toQ : ℝ) ≤ ((L2363Hi i).toQ : ℝ) := by
  intro i
  have h : (L2363Cq i).toQ ≤ (L2363Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2363Hwlo : ∀ i, ((L2363Cq i).toQ : ℝ) - ((L2363Lo i).toQ : ℝ) ≤ ((L2363Wq i).toQ : ℝ) := by
  intro i
  have h : (L2363Cq i).toQ - (L2363Lo i).toQ ≤ (L2363Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2363Hwhi : ∀ i, ((L2363Hi i).toQ : ℝ) - ((L2363Cq i).toQ : ℝ) ≤ ((L2363Wq i).toQ : ℝ) := by
  intro i
  have h : (L2363Hi i).toQ - (L2363Cq i).toQ ≤ (L2363Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2363Ctx : NLCtx L2363Cert :=
  mkCtx L2363Cert L2363Hlo L2363Hhi L2363Hwlo L2363Hwhi

/-- **The packed terminal accepts `L2363`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2363Term : pCheckTerm L2363W L2363Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2363TermPos : ∀ x ∈ L2363Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2363Ctx) L2363W_le L2363W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2363Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2363Shape pshapes_len)
    L2363Shape hpos hfoldPS L2363Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2363Bank {x : Fin 6 → ℝ} (hx : x ∈ L2363Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2363TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2364 -/

def L2364Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2364Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2364Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2364Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2364Cert : NLICert6 := mkRad2Cert L2364Lo L2364Hi L2364Cq L2364Wq

def L2364W : Fin 6 → PInt := rad2W L2364Cert

theorem L2364W_le : ∀ i, (L2364Cert.wq i).toQ ≤ (L2364W i).toQ := rad2W_le _

theorem L2364W_nonneg : ∀ i, 0 ≤ (L2364Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2364Wq i).toQ := by fin_cases i <;> norm_num [L2364Wq, QR.toQ]
  exact h

theorem L2364Shape : L2364Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2364Hlo : ∀ i, ((L2364Lo i).toQ : ℝ) ≤ ((L2364Cq i).toQ : ℝ) := by
  intro i
  have h : (L2364Lo i).toQ ≤ (L2364Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2364Hhi : ∀ i, ((L2364Cq i).toQ : ℝ) ≤ ((L2364Hi i).toQ : ℝ) := by
  intro i
  have h : (L2364Cq i).toQ ≤ (L2364Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2364Hwlo : ∀ i, ((L2364Cq i).toQ : ℝ) - ((L2364Lo i).toQ : ℝ) ≤ ((L2364Wq i).toQ : ℝ) := by
  intro i
  have h : (L2364Cq i).toQ - (L2364Lo i).toQ ≤ (L2364Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2364Hwhi : ∀ i, ((L2364Hi i).toQ : ℝ) - ((L2364Cq i).toQ : ℝ) ≤ ((L2364Wq i).toQ : ℝ) := by
  intro i
  have h : (L2364Hi i).toQ - (L2364Cq i).toQ ≤ (L2364Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2364Ctx : NLCtx L2364Cert :=
  mkCtx L2364Cert L2364Hlo L2364Hhi L2364Hwlo L2364Hwhi

/-- **The packed terminal accepts `L2364`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2364Term : pCheckTerm L2364W L2364Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2364TermPos : ∀ x ∈ L2364Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2364Ctx) L2364W_le L2364W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2364Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2364Shape pshapes_len)
    L2364Shape hpos hfoldPS L2364Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2364Bank {x : Fin 6 → ℝ} (hx : x ∈ L2364Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2364TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2365 -/

def L2365Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2365Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2365Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2365Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2365Cert : NLICert6 := mkRad2Cert L2365Lo L2365Hi L2365Cq L2365Wq

def L2365W : Fin 6 → PInt := rad2W L2365Cert

theorem L2365W_le : ∀ i, (L2365Cert.wq i).toQ ≤ (L2365W i).toQ := rad2W_le _

theorem L2365W_nonneg : ∀ i, 0 ≤ (L2365Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2365Wq i).toQ := by fin_cases i <;> norm_num [L2365Wq, QR.toQ]
  exact h

theorem L2365Shape : L2365Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2365Hlo : ∀ i, ((L2365Lo i).toQ : ℝ) ≤ ((L2365Cq i).toQ : ℝ) := by
  intro i
  have h : (L2365Lo i).toQ ≤ (L2365Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2365Hhi : ∀ i, ((L2365Cq i).toQ : ℝ) ≤ ((L2365Hi i).toQ : ℝ) := by
  intro i
  have h : (L2365Cq i).toQ ≤ (L2365Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2365Hwlo : ∀ i, ((L2365Cq i).toQ : ℝ) - ((L2365Lo i).toQ : ℝ) ≤ ((L2365Wq i).toQ : ℝ) := by
  intro i
  have h : (L2365Cq i).toQ - (L2365Lo i).toQ ≤ (L2365Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2365Hwhi : ∀ i, ((L2365Hi i).toQ : ℝ) - ((L2365Cq i).toQ : ℝ) ≤ ((L2365Wq i).toQ : ℝ) := by
  intro i
  have h : (L2365Hi i).toQ - (L2365Cq i).toQ ≤ (L2365Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2365Ctx : NLCtx L2365Cert :=
  mkCtx L2365Cert L2365Hlo L2365Hhi L2365Hwlo L2365Hwhi

/-- **The packed terminal accepts `L2365`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2365Term : pCheckTerm L2365W L2365Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2365TermPos : ∀ x ∈ L2365Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2365Ctx) L2365W_le L2365W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2365Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2365Shape pshapes_len)
    L2365Shape hpos hfoldPS L2365Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2365Bank {x : Fin 6 → ℝ} (hx : x ∈ L2365Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2365TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2366 -/

def L2366Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2366Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2366Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2366Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2366Cert : NLICert6 := mkRad2Cert L2366Lo L2366Hi L2366Cq L2366Wq

def L2366W : Fin 6 → PInt := rad2W L2366Cert

theorem L2366W_le : ∀ i, (L2366Cert.wq i).toQ ≤ (L2366W i).toQ := rad2W_le _

theorem L2366W_nonneg : ∀ i, 0 ≤ (L2366Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2366Wq i).toQ := by fin_cases i <;> norm_num [L2366Wq, QR.toQ]
  exact h

theorem L2366Shape : L2366Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2366Hlo : ∀ i, ((L2366Lo i).toQ : ℝ) ≤ ((L2366Cq i).toQ : ℝ) := by
  intro i
  have h : (L2366Lo i).toQ ≤ (L2366Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2366Hhi : ∀ i, ((L2366Cq i).toQ : ℝ) ≤ ((L2366Hi i).toQ : ℝ) := by
  intro i
  have h : (L2366Cq i).toQ ≤ (L2366Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2366Hwlo : ∀ i, ((L2366Cq i).toQ : ℝ) - ((L2366Lo i).toQ : ℝ) ≤ ((L2366Wq i).toQ : ℝ) := by
  intro i
  have h : (L2366Cq i).toQ - (L2366Lo i).toQ ≤ (L2366Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2366Hwhi : ∀ i, ((L2366Hi i).toQ : ℝ) - ((L2366Cq i).toQ : ℝ) ≤ ((L2366Wq i).toQ : ℝ) := by
  intro i
  have h : (L2366Hi i).toQ - (L2366Cq i).toQ ≤ (L2366Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2366Ctx : NLCtx L2366Cert :=
  mkCtx L2366Cert L2366Hlo L2366Hhi L2366Hwlo L2366Hwhi

/-- **The packed terminal accepts `L2366`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2366Term : pCheckTerm L2366W L2366Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2366TermPos : ∀ x ∈ L2366Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2366Ctx) L2366W_le L2366W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2366Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2366Shape pshapes_len)
    L2366Shape hpos hfoldPS L2366Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2366Bank {x : Fin 6 → ℝ} (hx : x ∈ L2366Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2366TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2367 -/

def L2367Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2367Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2367Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2367Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2367Cert : NLICert6 := mkRad2Cert L2367Lo L2367Hi L2367Cq L2367Wq

def L2367W : Fin 6 → PInt := rad2W L2367Cert

theorem L2367W_le : ∀ i, (L2367Cert.wq i).toQ ≤ (L2367W i).toQ := rad2W_le _

theorem L2367W_nonneg : ∀ i, 0 ≤ (L2367Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2367Wq i).toQ := by fin_cases i <;> norm_num [L2367Wq, QR.toQ]
  exact h

theorem L2367Shape : L2367Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2367Hlo : ∀ i, ((L2367Lo i).toQ : ℝ) ≤ ((L2367Cq i).toQ : ℝ) := by
  intro i
  have h : (L2367Lo i).toQ ≤ (L2367Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2367Hhi : ∀ i, ((L2367Cq i).toQ : ℝ) ≤ ((L2367Hi i).toQ : ℝ) := by
  intro i
  have h : (L2367Cq i).toQ ≤ (L2367Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2367Hwlo : ∀ i, ((L2367Cq i).toQ : ℝ) - ((L2367Lo i).toQ : ℝ) ≤ ((L2367Wq i).toQ : ℝ) := by
  intro i
  have h : (L2367Cq i).toQ - (L2367Lo i).toQ ≤ (L2367Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2367Hwhi : ∀ i, ((L2367Hi i).toQ : ℝ) - ((L2367Cq i).toQ : ℝ) ≤ ((L2367Wq i).toQ : ℝ) := by
  intro i
  have h : (L2367Hi i).toQ - (L2367Cq i).toQ ≤ (L2367Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2367Ctx : NLCtx L2367Cert :=
  mkCtx L2367Cert L2367Hlo L2367Hhi L2367Hwlo L2367Hwhi

/-- **The packed terminal accepts `L2367`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2367Term : pCheckTerm L2367W L2367Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2367TermPos : ∀ x ∈ L2367Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2367Ctx) L2367W_le L2367W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2367Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2367Shape pshapes_len)
    L2367Shape hpos hfoldPS L2367Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2367Bank {x : Fin 6 → ℝ} (hx : x ∈ L2367Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2367TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
