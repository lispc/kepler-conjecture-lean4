/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_158 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2528 -/

def L2528Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2528Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2528Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2528Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2528Cert : NLICert6 := mkRad2Cert L2528Lo L2528Hi L2528Cq L2528Wq

def L2528W : Fin 6 → PInt := rad2W L2528Cert

theorem L2528W_le : ∀ i, (L2528Cert.wq i).toQ ≤ (L2528W i).toQ := rad2W_le _

theorem L2528W_nonneg : ∀ i, 0 ≤ (L2528Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2528Wq i).toQ := by fin_cases i <;> norm_num [L2528Wq, QR.toQ]
  exact h

theorem L2528Shape : L2528Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2528Hlo : ∀ i, ((L2528Lo i).toQ : ℝ) ≤ ((L2528Cq i).toQ : ℝ) := by
  intro i
  have h : (L2528Lo i).toQ ≤ (L2528Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2528Hhi : ∀ i, ((L2528Cq i).toQ : ℝ) ≤ ((L2528Hi i).toQ : ℝ) := by
  intro i
  have h : (L2528Cq i).toQ ≤ (L2528Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2528Hwlo : ∀ i, ((L2528Cq i).toQ : ℝ) - ((L2528Lo i).toQ : ℝ) ≤ ((L2528Wq i).toQ : ℝ) := by
  intro i
  have h : (L2528Cq i).toQ - (L2528Lo i).toQ ≤ (L2528Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2528Hwhi : ∀ i, ((L2528Hi i).toQ : ℝ) - ((L2528Cq i).toQ : ℝ) ≤ ((L2528Wq i).toQ : ℝ) := by
  intro i
  have h : (L2528Hi i).toQ - (L2528Cq i).toQ ≤ (L2528Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2528Ctx : NLCtx L2528Cert :=
  mkCtx L2528Cert L2528Hlo L2528Hhi L2528Hwlo L2528Hwhi

/-- **The packed terminal accepts `L2528`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2528Term : pCheckTerm L2528W L2528Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2528TermPos : ∀ x ∈ L2528Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2528Ctx) L2528W_le L2528W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2528Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2528Shape pshapes_len)
    L2528Shape hpos hfoldPS L2528Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2528Bank {x : Fin 6 → ℝ} (hx : x ∈ L2528Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2528TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2529 -/

def L2529Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2529Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2529Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2529Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2529Cert : NLICert6 := mkRad2Cert L2529Lo L2529Hi L2529Cq L2529Wq

def L2529W : Fin 6 → PInt := rad2W L2529Cert

theorem L2529W_le : ∀ i, (L2529Cert.wq i).toQ ≤ (L2529W i).toQ := rad2W_le _

theorem L2529W_nonneg : ∀ i, 0 ≤ (L2529Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2529Wq i).toQ := by fin_cases i <;> norm_num [L2529Wq, QR.toQ]
  exact h

theorem L2529Shape : L2529Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2529Hlo : ∀ i, ((L2529Lo i).toQ : ℝ) ≤ ((L2529Cq i).toQ : ℝ) := by
  intro i
  have h : (L2529Lo i).toQ ≤ (L2529Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2529Hhi : ∀ i, ((L2529Cq i).toQ : ℝ) ≤ ((L2529Hi i).toQ : ℝ) := by
  intro i
  have h : (L2529Cq i).toQ ≤ (L2529Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2529Hwlo : ∀ i, ((L2529Cq i).toQ : ℝ) - ((L2529Lo i).toQ : ℝ) ≤ ((L2529Wq i).toQ : ℝ) := by
  intro i
  have h : (L2529Cq i).toQ - (L2529Lo i).toQ ≤ (L2529Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2529Hwhi : ∀ i, ((L2529Hi i).toQ : ℝ) - ((L2529Cq i).toQ : ℝ) ≤ ((L2529Wq i).toQ : ℝ) := by
  intro i
  have h : (L2529Hi i).toQ - (L2529Cq i).toQ ≤ (L2529Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2529Ctx : NLCtx L2529Cert :=
  mkCtx L2529Cert L2529Hlo L2529Hhi L2529Hwlo L2529Hwhi

/-- **The packed terminal accepts `L2529`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2529Term : pCheckTerm L2529W L2529Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2529TermPos : ∀ x ∈ L2529Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2529Ctx) L2529W_le L2529W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2529Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2529Shape pshapes_len)
    L2529Shape hpos hfoldPS L2529Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2529Bank {x : Fin 6 → ℝ} (hx : x ∈ L2529Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2529TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2530 -/

def L2530Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2530Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2530Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2530Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2530Cert : NLICert6 := mkRad2Cert L2530Lo L2530Hi L2530Cq L2530Wq

def L2530W : Fin 6 → PInt := rad2W L2530Cert

theorem L2530W_le : ∀ i, (L2530Cert.wq i).toQ ≤ (L2530W i).toQ := rad2W_le _

theorem L2530W_nonneg : ∀ i, 0 ≤ (L2530Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2530Wq i).toQ := by fin_cases i <;> norm_num [L2530Wq, QR.toQ]
  exact h

theorem L2530Shape : L2530Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2530Hlo : ∀ i, ((L2530Lo i).toQ : ℝ) ≤ ((L2530Cq i).toQ : ℝ) := by
  intro i
  have h : (L2530Lo i).toQ ≤ (L2530Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2530Hhi : ∀ i, ((L2530Cq i).toQ : ℝ) ≤ ((L2530Hi i).toQ : ℝ) := by
  intro i
  have h : (L2530Cq i).toQ ≤ (L2530Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2530Hwlo : ∀ i, ((L2530Cq i).toQ : ℝ) - ((L2530Lo i).toQ : ℝ) ≤ ((L2530Wq i).toQ : ℝ) := by
  intro i
  have h : (L2530Cq i).toQ - (L2530Lo i).toQ ≤ (L2530Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2530Hwhi : ∀ i, ((L2530Hi i).toQ : ℝ) - ((L2530Cq i).toQ : ℝ) ≤ ((L2530Wq i).toQ : ℝ) := by
  intro i
  have h : (L2530Hi i).toQ - (L2530Cq i).toQ ≤ (L2530Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2530Ctx : NLCtx L2530Cert :=
  mkCtx L2530Cert L2530Hlo L2530Hhi L2530Hwlo L2530Hwhi

/-- **The packed terminal accepts `L2530`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2530Term : pCheckTerm L2530W L2530Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2530TermPos : ∀ x ∈ L2530Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2530Ctx) L2530W_le L2530W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2530Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2530Shape pshapes_len)
    L2530Shape hpos hfoldPS L2530Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2530Bank {x : Fin 6 → ℝ} (hx : x ∈ L2530Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2530TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2531 -/

def L2531Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2531Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2531Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2531Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2531Cert : NLICert6 := mkRad2Cert L2531Lo L2531Hi L2531Cq L2531Wq

def L2531W : Fin 6 → PInt := rad2W L2531Cert

theorem L2531W_le : ∀ i, (L2531Cert.wq i).toQ ≤ (L2531W i).toQ := rad2W_le _

theorem L2531W_nonneg : ∀ i, 0 ≤ (L2531Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2531Wq i).toQ := by fin_cases i <;> norm_num [L2531Wq, QR.toQ]
  exact h

theorem L2531Shape : L2531Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2531Hlo : ∀ i, ((L2531Lo i).toQ : ℝ) ≤ ((L2531Cq i).toQ : ℝ) := by
  intro i
  have h : (L2531Lo i).toQ ≤ (L2531Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2531Hhi : ∀ i, ((L2531Cq i).toQ : ℝ) ≤ ((L2531Hi i).toQ : ℝ) := by
  intro i
  have h : (L2531Cq i).toQ ≤ (L2531Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2531Hwlo : ∀ i, ((L2531Cq i).toQ : ℝ) - ((L2531Lo i).toQ : ℝ) ≤ ((L2531Wq i).toQ : ℝ) := by
  intro i
  have h : (L2531Cq i).toQ - (L2531Lo i).toQ ≤ (L2531Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2531Hwhi : ∀ i, ((L2531Hi i).toQ : ℝ) - ((L2531Cq i).toQ : ℝ) ≤ ((L2531Wq i).toQ : ℝ) := by
  intro i
  have h : (L2531Hi i).toQ - (L2531Cq i).toQ ≤ (L2531Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2531Ctx : NLCtx L2531Cert :=
  mkCtx L2531Cert L2531Hlo L2531Hhi L2531Hwlo L2531Hwhi

/-- **The packed terminal accepts `L2531`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2531Term : pCheckTerm L2531W L2531Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2531TermPos : ∀ x ∈ L2531Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2531Ctx) L2531W_le L2531W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2531Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2531Shape pshapes_len)
    L2531Shape hpos hfoldPS L2531Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2531Bank {x : Fin 6 → ℝ} (hx : x ∈ L2531Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2531TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2532 -/

def L2532Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2532Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2532Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2532Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2532Cert : NLICert6 := mkRad2Cert L2532Lo L2532Hi L2532Cq L2532Wq

def L2532W : Fin 6 → PInt := rad2W L2532Cert

theorem L2532W_le : ∀ i, (L2532Cert.wq i).toQ ≤ (L2532W i).toQ := rad2W_le _

theorem L2532W_nonneg : ∀ i, 0 ≤ (L2532Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2532Wq i).toQ := by fin_cases i <;> norm_num [L2532Wq, QR.toQ]
  exact h

theorem L2532Shape : L2532Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2532Hlo : ∀ i, ((L2532Lo i).toQ : ℝ) ≤ ((L2532Cq i).toQ : ℝ) := by
  intro i
  have h : (L2532Lo i).toQ ≤ (L2532Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2532Hhi : ∀ i, ((L2532Cq i).toQ : ℝ) ≤ ((L2532Hi i).toQ : ℝ) := by
  intro i
  have h : (L2532Cq i).toQ ≤ (L2532Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2532Hwlo : ∀ i, ((L2532Cq i).toQ : ℝ) - ((L2532Lo i).toQ : ℝ) ≤ ((L2532Wq i).toQ : ℝ) := by
  intro i
  have h : (L2532Cq i).toQ - (L2532Lo i).toQ ≤ (L2532Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2532Hwhi : ∀ i, ((L2532Hi i).toQ : ℝ) - ((L2532Cq i).toQ : ℝ) ≤ ((L2532Wq i).toQ : ℝ) := by
  intro i
  have h : (L2532Hi i).toQ - (L2532Cq i).toQ ≤ (L2532Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2532Ctx : NLCtx L2532Cert :=
  mkCtx L2532Cert L2532Hlo L2532Hhi L2532Hwlo L2532Hwhi

/-- **The packed terminal accepts `L2532`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2532Term : pCheckTerm L2532W L2532Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2532TermPos : ∀ x ∈ L2532Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2532Ctx) L2532W_le L2532W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2532Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2532Shape pshapes_len)
    L2532Shape hpos hfoldPS L2532Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2532Bank {x : Fin 6 → ℝ} (hx : x ∈ L2532Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2532TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2533 -/

def L2533Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2533Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2533Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2533Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2533Cert : NLICert6 := mkRad2Cert L2533Lo L2533Hi L2533Cq L2533Wq

def L2533W : Fin 6 → PInt := rad2W L2533Cert

theorem L2533W_le : ∀ i, (L2533Cert.wq i).toQ ≤ (L2533W i).toQ := rad2W_le _

theorem L2533W_nonneg : ∀ i, 0 ≤ (L2533Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2533Wq i).toQ := by fin_cases i <;> norm_num [L2533Wq, QR.toQ]
  exact h

theorem L2533Shape : L2533Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2533Hlo : ∀ i, ((L2533Lo i).toQ : ℝ) ≤ ((L2533Cq i).toQ : ℝ) := by
  intro i
  have h : (L2533Lo i).toQ ≤ (L2533Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2533Hhi : ∀ i, ((L2533Cq i).toQ : ℝ) ≤ ((L2533Hi i).toQ : ℝ) := by
  intro i
  have h : (L2533Cq i).toQ ≤ (L2533Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2533Hwlo : ∀ i, ((L2533Cq i).toQ : ℝ) - ((L2533Lo i).toQ : ℝ) ≤ ((L2533Wq i).toQ : ℝ) := by
  intro i
  have h : (L2533Cq i).toQ - (L2533Lo i).toQ ≤ (L2533Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2533Hwhi : ∀ i, ((L2533Hi i).toQ : ℝ) - ((L2533Cq i).toQ : ℝ) ≤ ((L2533Wq i).toQ : ℝ) := by
  intro i
  have h : (L2533Hi i).toQ - (L2533Cq i).toQ ≤ (L2533Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2533Ctx : NLCtx L2533Cert :=
  mkCtx L2533Cert L2533Hlo L2533Hhi L2533Hwlo L2533Hwhi

/-- **The packed terminal accepts `L2533`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2533Term : pCheckTerm L2533W L2533Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2533TermPos : ∀ x ∈ L2533Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2533Ctx) L2533W_le L2533W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2533Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2533Shape pshapes_len)
    L2533Shape hpos hfoldPS L2533Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2533Bank {x : Fin 6 → ℝ} (hx : x ∈ L2533Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2533TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2534 -/

def L2534Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2534Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2534Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2534Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2534Cert : NLICert6 := mkRad2Cert L2534Lo L2534Hi L2534Cq L2534Wq

def L2534W : Fin 6 → PInt := rad2W L2534Cert

theorem L2534W_le : ∀ i, (L2534Cert.wq i).toQ ≤ (L2534W i).toQ := rad2W_le _

theorem L2534W_nonneg : ∀ i, 0 ≤ (L2534Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2534Wq i).toQ := by fin_cases i <;> norm_num [L2534Wq, QR.toQ]
  exact h

theorem L2534Shape : L2534Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2534Hlo : ∀ i, ((L2534Lo i).toQ : ℝ) ≤ ((L2534Cq i).toQ : ℝ) := by
  intro i
  have h : (L2534Lo i).toQ ≤ (L2534Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2534Hhi : ∀ i, ((L2534Cq i).toQ : ℝ) ≤ ((L2534Hi i).toQ : ℝ) := by
  intro i
  have h : (L2534Cq i).toQ ≤ (L2534Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2534Hwlo : ∀ i, ((L2534Cq i).toQ : ℝ) - ((L2534Lo i).toQ : ℝ) ≤ ((L2534Wq i).toQ : ℝ) := by
  intro i
  have h : (L2534Cq i).toQ - (L2534Lo i).toQ ≤ (L2534Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2534Hwhi : ∀ i, ((L2534Hi i).toQ : ℝ) - ((L2534Cq i).toQ : ℝ) ≤ ((L2534Wq i).toQ : ℝ) := by
  intro i
  have h : (L2534Hi i).toQ - (L2534Cq i).toQ ≤ (L2534Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2534Ctx : NLCtx L2534Cert :=
  mkCtx L2534Cert L2534Hlo L2534Hhi L2534Hwlo L2534Hwhi

/-- **The packed terminal accepts `L2534`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2534Term : pCheckTerm L2534W L2534Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2534TermPos : ∀ x ∈ L2534Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2534Ctx) L2534W_le L2534W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2534Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2534Shape pshapes_len)
    L2534Shape hpos hfoldPS L2534Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2534Bank {x : Fin 6 → ℝ} (hx : x ∈ L2534Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2534TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2535 -/

def L2535Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2535Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2535Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2535Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2535Cert : NLICert6 := mkRad2Cert L2535Lo L2535Hi L2535Cq L2535Wq

def L2535W : Fin 6 → PInt := rad2W L2535Cert

theorem L2535W_le : ∀ i, (L2535Cert.wq i).toQ ≤ (L2535W i).toQ := rad2W_le _

theorem L2535W_nonneg : ∀ i, 0 ≤ (L2535Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2535Wq i).toQ := by fin_cases i <;> norm_num [L2535Wq, QR.toQ]
  exact h

theorem L2535Shape : L2535Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2535Hlo : ∀ i, ((L2535Lo i).toQ : ℝ) ≤ ((L2535Cq i).toQ : ℝ) := by
  intro i
  have h : (L2535Lo i).toQ ≤ (L2535Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2535Hhi : ∀ i, ((L2535Cq i).toQ : ℝ) ≤ ((L2535Hi i).toQ : ℝ) := by
  intro i
  have h : (L2535Cq i).toQ ≤ (L2535Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2535Hwlo : ∀ i, ((L2535Cq i).toQ : ℝ) - ((L2535Lo i).toQ : ℝ) ≤ ((L2535Wq i).toQ : ℝ) := by
  intro i
  have h : (L2535Cq i).toQ - (L2535Lo i).toQ ≤ (L2535Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2535Hwhi : ∀ i, ((L2535Hi i).toQ : ℝ) - ((L2535Cq i).toQ : ℝ) ≤ ((L2535Wq i).toQ : ℝ) := by
  intro i
  have h : (L2535Hi i).toQ - (L2535Cq i).toQ ≤ (L2535Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2535Ctx : NLCtx L2535Cert :=
  mkCtx L2535Cert L2535Hlo L2535Hhi L2535Hwlo L2535Hwhi

/-- **The packed terminal accepts `L2535`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2535Term : pCheckTerm L2535W L2535Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2535TermPos : ∀ x ∈ L2535Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2535Ctx) L2535W_le L2535W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2535Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2535Shape pshapes_len)
    L2535Shape hpos hfoldPS L2535Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2535Bank {x : Fin 6 → ℝ} (hx : x ∈ L2535Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2535TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2536 -/

def L2536Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2536Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2536Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2536Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2536Cert : NLICert6 := mkRad2Cert L2536Lo L2536Hi L2536Cq L2536Wq

def L2536W : Fin 6 → PInt := rad2W L2536Cert

theorem L2536W_le : ∀ i, (L2536Cert.wq i).toQ ≤ (L2536W i).toQ := rad2W_le _

theorem L2536W_nonneg : ∀ i, 0 ≤ (L2536Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2536Wq i).toQ := by fin_cases i <;> norm_num [L2536Wq, QR.toQ]
  exact h

theorem L2536Shape : L2536Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2536Hlo : ∀ i, ((L2536Lo i).toQ : ℝ) ≤ ((L2536Cq i).toQ : ℝ) := by
  intro i
  have h : (L2536Lo i).toQ ≤ (L2536Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2536Hhi : ∀ i, ((L2536Cq i).toQ : ℝ) ≤ ((L2536Hi i).toQ : ℝ) := by
  intro i
  have h : (L2536Cq i).toQ ≤ (L2536Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2536Hwlo : ∀ i, ((L2536Cq i).toQ : ℝ) - ((L2536Lo i).toQ : ℝ) ≤ ((L2536Wq i).toQ : ℝ) := by
  intro i
  have h : (L2536Cq i).toQ - (L2536Lo i).toQ ≤ (L2536Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2536Hwhi : ∀ i, ((L2536Hi i).toQ : ℝ) - ((L2536Cq i).toQ : ℝ) ≤ ((L2536Wq i).toQ : ℝ) := by
  intro i
  have h : (L2536Hi i).toQ - (L2536Cq i).toQ ≤ (L2536Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2536Ctx : NLCtx L2536Cert :=
  mkCtx L2536Cert L2536Hlo L2536Hhi L2536Hwlo L2536Hwhi

/-- **The packed terminal accepts `L2536`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2536Term : pCheckTerm L2536W L2536Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2536TermPos : ∀ x ∈ L2536Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2536Ctx) L2536W_le L2536W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2536Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2536Shape pshapes_len)
    L2536Shape hpos hfoldPS L2536Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2536Bank {x : Fin 6 → ℝ} (hx : x ∈ L2536Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2536TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2537 -/

def L2537Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2537Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2537Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2537Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2537Cert : NLICert6 := mkRad2Cert L2537Lo L2537Hi L2537Cq L2537Wq

def L2537W : Fin 6 → PInt := rad2W L2537Cert

theorem L2537W_le : ∀ i, (L2537Cert.wq i).toQ ≤ (L2537W i).toQ := rad2W_le _

theorem L2537W_nonneg : ∀ i, 0 ≤ (L2537Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2537Wq i).toQ := by fin_cases i <;> norm_num [L2537Wq, QR.toQ]
  exact h

theorem L2537Shape : L2537Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2537Hlo : ∀ i, ((L2537Lo i).toQ : ℝ) ≤ ((L2537Cq i).toQ : ℝ) := by
  intro i
  have h : (L2537Lo i).toQ ≤ (L2537Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2537Hhi : ∀ i, ((L2537Cq i).toQ : ℝ) ≤ ((L2537Hi i).toQ : ℝ) := by
  intro i
  have h : (L2537Cq i).toQ ≤ (L2537Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2537Hwlo : ∀ i, ((L2537Cq i).toQ : ℝ) - ((L2537Lo i).toQ : ℝ) ≤ ((L2537Wq i).toQ : ℝ) := by
  intro i
  have h : (L2537Cq i).toQ - (L2537Lo i).toQ ≤ (L2537Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2537Hwhi : ∀ i, ((L2537Hi i).toQ : ℝ) - ((L2537Cq i).toQ : ℝ) ≤ ((L2537Wq i).toQ : ℝ) := by
  intro i
  have h : (L2537Hi i).toQ - (L2537Cq i).toQ ≤ (L2537Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2537Ctx : NLCtx L2537Cert :=
  mkCtx L2537Cert L2537Hlo L2537Hhi L2537Hwlo L2537Hwhi

/-- **The packed terminal accepts `L2537`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2537Term : pCheckTerm L2537W L2537Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2537TermPos : ∀ x ∈ L2537Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2537Ctx) L2537W_le L2537W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2537Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2537Shape pshapes_len)
    L2537Shape hpos hfoldPS L2537Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2537Bank {x : Fin 6 → ℝ} (hx : x ∈ L2537Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2537TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2538 -/

def L2538Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2538Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2538Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2538Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2538Cert : NLICert6 := mkRad2Cert L2538Lo L2538Hi L2538Cq L2538Wq

def L2538W : Fin 6 → PInt := rad2W L2538Cert

theorem L2538W_le : ∀ i, (L2538Cert.wq i).toQ ≤ (L2538W i).toQ := rad2W_le _

theorem L2538W_nonneg : ∀ i, 0 ≤ (L2538Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2538Wq i).toQ := by fin_cases i <;> norm_num [L2538Wq, QR.toQ]
  exact h

theorem L2538Shape : L2538Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2538Hlo : ∀ i, ((L2538Lo i).toQ : ℝ) ≤ ((L2538Cq i).toQ : ℝ) := by
  intro i
  have h : (L2538Lo i).toQ ≤ (L2538Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2538Hhi : ∀ i, ((L2538Cq i).toQ : ℝ) ≤ ((L2538Hi i).toQ : ℝ) := by
  intro i
  have h : (L2538Cq i).toQ ≤ (L2538Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2538Hwlo : ∀ i, ((L2538Cq i).toQ : ℝ) - ((L2538Lo i).toQ : ℝ) ≤ ((L2538Wq i).toQ : ℝ) := by
  intro i
  have h : (L2538Cq i).toQ - (L2538Lo i).toQ ≤ (L2538Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2538Hwhi : ∀ i, ((L2538Hi i).toQ : ℝ) - ((L2538Cq i).toQ : ℝ) ≤ ((L2538Wq i).toQ : ℝ) := by
  intro i
  have h : (L2538Hi i).toQ - (L2538Cq i).toQ ≤ (L2538Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2538Ctx : NLCtx L2538Cert :=
  mkCtx L2538Cert L2538Hlo L2538Hhi L2538Hwlo L2538Hwhi

/-- **The packed terminal accepts `L2538`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2538Term : pCheckTerm L2538W L2538Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2538TermPos : ∀ x ∈ L2538Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2538Ctx) L2538W_le L2538W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2538Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2538Shape pshapes_len)
    L2538Shape hpos hfoldPS L2538Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2538Bank {x : Fin 6 → ℝ} (hx : x ∈ L2538Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2538TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2539 -/

def L2539Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2539Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2539Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2539Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2539Cert : NLICert6 := mkRad2Cert L2539Lo L2539Hi L2539Cq L2539Wq

def L2539W : Fin 6 → PInt := rad2W L2539Cert

theorem L2539W_le : ∀ i, (L2539Cert.wq i).toQ ≤ (L2539W i).toQ := rad2W_le _

theorem L2539W_nonneg : ∀ i, 0 ≤ (L2539Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2539Wq i).toQ := by fin_cases i <;> norm_num [L2539Wq, QR.toQ]
  exact h

theorem L2539Shape : L2539Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2539Hlo : ∀ i, ((L2539Lo i).toQ : ℝ) ≤ ((L2539Cq i).toQ : ℝ) := by
  intro i
  have h : (L2539Lo i).toQ ≤ (L2539Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2539Hhi : ∀ i, ((L2539Cq i).toQ : ℝ) ≤ ((L2539Hi i).toQ : ℝ) := by
  intro i
  have h : (L2539Cq i).toQ ≤ (L2539Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2539Hwlo : ∀ i, ((L2539Cq i).toQ : ℝ) - ((L2539Lo i).toQ : ℝ) ≤ ((L2539Wq i).toQ : ℝ) := by
  intro i
  have h : (L2539Cq i).toQ - (L2539Lo i).toQ ≤ (L2539Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2539Hwhi : ∀ i, ((L2539Hi i).toQ : ℝ) - ((L2539Cq i).toQ : ℝ) ≤ ((L2539Wq i).toQ : ℝ) := by
  intro i
  have h : (L2539Hi i).toQ - (L2539Cq i).toQ ≤ (L2539Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2539Ctx : NLCtx L2539Cert :=
  mkCtx L2539Cert L2539Hlo L2539Hhi L2539Hwlo L2539Hwhi

/-- **The packed terminal accepts `L2539`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2539Term : pCheckTerm L2539W L2539Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2539TermPos : ∀ x ∈ L2539Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2539Ctx) L2539W_le L2539W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2539Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2539Shape pshapes_len)
    L2539Shape hpos hfoldPS L2539Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2539Bank {x : Fin 6 → ℝ} (hx : x ∈ L2539Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2539TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2540 -/

def L2540Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2540Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2540Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2540Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2540Cert : NLICert6 := mkRad2Cert L2540Lo L2540Hi L2540Cq L2540Wq

def L2540W : Fin 6 → PInt := rad2W L2540Cert

theorem L2540W_le : ∀ i, (L2540Cert.wq i).toQ ≤ (L2540W i).toQ := rad2W_le _

theorem L2540W_nonneg : ∀ i, 0 ≤ (L2540Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2540Wq i).toQ := by fin_cases i <;> norm_num [L2540Wq, QR.toQ]
  exact h

theorem L2540Shape : L2540Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2540Hlo : ∀ i, ((L2540Lo i).toQ : ℝ) ≤ ((L2540Cq i).toQ : ℝ) := by
  intro i
  have h : (L2540Lo i).toQ ≤ (L2540Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2540Hhi : ∀ i, ((L2540Cq i).toQ : ℝ) ≤ ((L2540Hi i).toQ : ℝ) := by
  intro i
  have h : (L2540Cq i).toQ ≤ (L2540Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2540Hwlo : ∀ i, ((L2540Cq i).toQ : ℝ) - ((L2540Lo i).toQ : ℝ) ≤ ((L2540Wq i).toQ : ℝ) := by
  intro i
  have h : (L2540Cq i).toQ - (L2540Lo i).toQ ≤ (L2540Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2540Hwhi : ∀ i, ((L2540Hi i).toQ : ℝ) - ((L2540Cq i).toQ : ℝ) ≤ ((L2540Wq i).toQ : ℝ) := by
  intro i
  have h : (L2540Hi i).toQ - (L2540Cq i).toQ ≤ (L2540Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2540Ctx : NLCtx L2540Cert :=
  mkCtx L2540Cert L2540Hlo L2540Hhi L2540Hwlo L2540Hwhi

/-- **The packed terminal accepts `L2540`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2540Term : pCheckTerm L2540W L2540Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2540TermPos : ∀ x ∈ L2540Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2540Ctx) L2540W_le L2540W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2540Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2540Shape pshapes_len)
    L2540Shape hpos hfoldPS L2540Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2540Bank {x : Fin 6 → ℝ} (hx : x ∈ L2540Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2540TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2541 -/

def L2541Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2541Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2541Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2541Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2541Cert : NLICert6 := mkRad2Cert L2541Lo L2541Hi L2541Cq L2541Wq

def L2541W : Fin 6 → PInt := rad2W L2541Cert

theorem L2541W_le : ∀ i, (L2541Cert.wq i).toQ ≤ (L2541W i).toQ := rad2W_le _

theorem L2541W_nonneg : ∀ i, 0 ≤ (L2541Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2541Wq i).toQ := by fin_cases i <;> norm_num [L2541Wq, QR.toQ]
  exact h

theorem L2541Shape : L2541Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2541Hlo : ∀ i, ((L2541Lo i).toQ : ℝ) ≤ ((L2541Cq i).toQ : ℝ) := by
  intro i
  have h : (L2541Lo i).toQ ≤ (L2541Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2541Hhi : ∀ i, ((L2541Cq i).toQ : ℝ) ≤ ((L2541Hi i).toQ : ℝ) := by
  intro i
  have h : (L2541Cq i).toQ ≤ (L2541Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2541Hwlo : ∀ i, ((L2541Cq i).toQ : ℝ) - ((L2541Lo i).toQ : ℝ) ≤ ((L2541Wq i).toQ : ℝ) := by
  intro i
  have h : (L2541Cq i).toQ - (L2541Lo i).toQ ≤ (L2541Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2541Hwhi : ∀ i, ((L2541Hi i).toQ : ℝ) - ((L2541Cq i).toQ : ℝ) ≤ ((L2541Wq i).toQ : ℝ) := by
  intro i
  have h : (L2541Hi i).toQ - (L2541Cq i).toQ ≤ (L2541Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2541Ctx : NLCtx L2541Cert :=
  mkCtx L2541Cert L2541Hlo L2541Hhi L2541Hwlo L2541Hwhi

/-- **The packed terminal accepts `L2541`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2541Term : pCheckTerm L2541W L2541Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2541TermPos : ∀ x ∈ L2541Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2541Ctx) L2541W_le L2541W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2541Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2541Shape pshapes_len)
    L2541Shape hpos hfoldPS L2541Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2541Bank {x : Fin 6 → ℝ} (hx : x ∈ L2541Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2541TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2542 -/

def L2542Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2542Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2542Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2542Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2542Cert : NLICert6 := mkRad2Cert L2542Lo L2542Hi L2542Cq L2542Wq

def L2542W : Fin 6 → PInt := rad2W L2542Cert

theorem L2542W_le : ∀ i, (L2542Cert.wq i).toQ ≤ (L2542W i).toQ := rad2W_le _

theorem L2542W_nonneg : ∀ i, 0 ≤ (L2542Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2542Wq i).toQ := by fin_cases i <;> norm_num [L2542Wq, QR.toQ]
  exact h

theorem L2542Shape : L2542Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2542Hlo : ∀ i, ((L2542Lo i).toQ : ℝ) ≤ ((L2542Cq i).toQ : ℝ) := by
  intro i
  have h : (L2542Lo i).toQ ≤ (L2542Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2542Hhi : ∀ i, ((L2542Cq i).toQ : ℝ) ≤ ((L2542Hi i).toQ : ℝ) := by
  intro i
  have h : (L2542Cq i).toQ ≤ (L2542Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2542Hwlo : ∀ i, ((L2542Cq i).toQ : ℝ) - ((L2542Lo i).toQ : ℝ) ≤ ((L2542Wq i).toQ : ℝ) := by
  intro i
  have h : (L2542Cq i).toQ - (L2542Lo i).toQ ≤ (L2542Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2542Hwhi : ∀ i, ((L2542Hi i).toQ : ℝ) - ((L2542Cq i).toQ : ℝ) ≤ ((L2542Wq i).toQ : ℝ) := by
  intro i
  have h : (L2542Hi i).toQ - (L2542Cq i).toQ ≤ (L2542Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2542Ctx : NLCtx L2542Cert :=
  mkCtx L2542Cert L2542Hlo L2542Hhi L2542Hwlo L2542Hwhi

/-- **The packed terminal accepts `L2542`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2542Term : pCheckTerm L2542W L2542Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2542TermPos : ∀ x ∈ L2542Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2542Ctx) L2542W_le L2542W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2542Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2542Shape pshapes_len)
    L2542Shape hpos hfoldPS L2542Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2542Bank {x : Fin 6 → ℝ} (hx : x ∈ L2542Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2542TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2543 -/

def L2543Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2543Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2543Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2543Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2543Cert : NLICert6 := mkRad2Cert L2543Lo L2543Hi L2543Cq L2543Wq

def L2543W : Fin 6 → PInt := rad2W L2543Cert

theorem L2543W_le : ∀ i, (L2543Cert.wq i).toQ ≤ (L2543W i).toQ := rad2W_le _

theorem L2543W_nonneg : ∀ i, 0 ≤ (L2543Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2543Wq i).toQ := by fin_cases i <;> norm_num [L2543Wq, QR.toQ]
  exact h

theorem L2543Shape : L2543Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2543Hlo : ∀ i, ((L2543Lo i).toQ : ℝ) ≤ ((L2543Cq i).toQ : ℝ) := by
  intro i
  have h : (L2543Lo i).toQ ≤ (L2543Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2543Hhi : ∀ i, ((L2543Cq i).toQ : ℝ) ≤ ((L2543Hi i).toQ : ℝ) := by
  intro i
  have h : (L2543Cq i).toQ ≤ (L2543Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2543Hwlo : ∀ i, ((L2543Cq i).toQ : ℝ) - ((L2543Lo i).toQ : ℝ) ≤ ((L2543Wq i).toQ : ℝ) := by
  intro i
  have h : (L2543Cq i).toQ - (L2543Lo i).toQ ≤ (L2543Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2543Hwhi : ∀ i, ((L2543Hi i).toQ : ℝ) - ((L2543Cq i).toQ : ℝ) ≤ ((L2543Wq i).toQ : ℝ) := by
  intro i
  have h : (L2543Hi i).toQ - (L2543Cq i).toQ ≤ (L2543Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2543Ctx : NLCtx L2543Cert :=
  mkCtx L2543Cert L2543Hlo L2543Hhi L2543Hwlo L2543Hwhi

/-- **The packed terminal accepts `L2543`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2543Term : pCheckTerm L2543W L2543Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2543TermPos : ∀ x ∈ L2543Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2543Ctx) L2543W_le L2543W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2543Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2543Shape pshapes_len)
    L2543Shape hpos hfoldPS L2543Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2543Bank {x : Fin 6 → ℝ} (hx : x ∈ L2543Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2543TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
