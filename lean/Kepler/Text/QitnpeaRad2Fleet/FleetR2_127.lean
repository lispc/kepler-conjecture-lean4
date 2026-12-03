/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_127 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2032 -/

def L2032Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L2032Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2032Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2032Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2032Cert : NLICert6 := mkRad2Cert L2032Lo L2032Hi L2032Cq L2032Wq

def L2032W : Fin 6 → PInt := rad2W L2032Cert

theorem L2032W_le : ∀ i, (L2032Cert.wq i).toQ ≤ (L2032W i).toQ := rad2W_le _

theorem L2032W_nonneg : ∀ i, 0 ≤ (L2032Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2032Wq i).toQ := by fin_cases i <;> norm_num [L2032Wq, QR.toQ]
  exact h

theorem L2032Shape : L2032Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2032Hlo : ∀ i, ((L2032Lo i).toQ : ℝ) ≤ ((L2032Cq i).toQ : ℝ) := by
  intro i
  have h : (L2032Lo i).toQ ≤ (L2032Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2032Hhi : ∀ i, ((L2032Cq i).toQ : ℝ) ≤ ((L2032Hi i).toQ : ℝ) := by
  intro i
  have h : (L2032Cq i).toQ ≤ (L2032Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2032Hwlo : ∀ i, ((L2032Cq i).toQ : ℝ) - ((L2032Lo i).toQ : ℝ) ≤ ((L2032Wq i).toQ : ℝ) := by
  intro i
  have h : (L2032Cq i).toQ - (L2032Lo i).toQ ≤ (L2032Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2032Hwhi : ∀ i, ((L2032Hi i).toQ : ℝ) - ((L2032Cq i).toQ : ℝ) ≤ ((L2032Wq i).toQ : ℝ) := by
  intro i
  have h : (L2032Hi i).toQ - (L2032Cq i).toQ ≤ (L2032Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2032Ctx : NLCtx L2032Cert :=
  mkCtx L2032Cert L2032Hlo L2032Hhi L2032Hwlo L2032Hwhi

/-- **The packed terminal accepts `L2032`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2032Term : pCheckTerm L2032W L2032Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2032TermPos : ∀ x ∈ L2032Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2032Ctx) L2032W_le L2032W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2032Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2032Shape pshapes_len)
    L2032Shape hpos hfoldPS L2032Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2032Bank {x : Fin 6 → ℝ} (hx : x ∈ L2032Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2032TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2033 -/

def L2033Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2033Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2033Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2033Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2033Cert : NLICert6 := mkRad2Cert L2033Lo L2033Hi L2033Cq L2033Wq

def L2033W : Fin 6 → PInt := rad2W L2033Cert

theorem L2033W_le : ∀ i, (L2033Cert.wq i).toQ ≤ (L2033W i).toQ := rad2W_le _

theorem L2033W_nonneg : ∀ i, 0 ≤ (L2033Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2033Wq i).toQ := by fin_cases i <;> norm_num [L2033Wq, QR.toQ]
  exact h

theorem L2033Shape : L2033Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2033Hlo : ∀ i, ((L2033Lo i).toQ : ℝ) ≤ ((L2033Cq i).toQ : ℝ) := by
  intro i
  have h : (L2033Lo i).toQ ≤ (L2033Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2033Hhi : ∀ i, ((L2033Cq i).toQ : ℝ) ≤ ((L2033Hi i).toQ : ℝ) := by
  intro i
  have h : (L2033Cq i).toQ ≤ (L2033Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2033Hwlo : ∀ i, ((L2033Cq i).toQ : ℝ) - ((L2033Lo i).toQ : ℝ) ≤ ((L2033Wq i).toQ : ℝ) := by
  intro i
  have h : (L2033Cq i).toQ - (L2033Lo i).toQ ≤ (L2033Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2033Hwhi : ∀ i, ((L2033Hi i).toQ : ℝ) - ((L2033Cq i).toQ : ℝ) ≤ ((L2033Wq i).toQ : ℝ) := by
  intro i
  have h : (L2033Hi i).toQ - (L2033Cq i).toQ ≤ (L2033Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2033Ctx : NLCtx L2033Cert :=
  mkCtx L2033Cert L2033Hlo L2033Hhi L2033Hwlo L2033Hwhi

/-- **The packed terminal accepts `L2033`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2033Term : pCheckTerm L2033W L2033Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2033TermPos : ∀ x ∈ L2033Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2033Ctx) L2033W_le L2033W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2033Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2033Shape pshapes_len)
    L2033Shape hpos hfoldPS L2033Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2033Bank {x : Fin 6 → ℝ} (hx : x ∈ L2033Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2033TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2034 -/

def L2034Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L2034Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2034Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2034Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2034Cert : NLICert6 := mkRad2Cert L2034Lo L2034Hi L2034Cq L2034Wq

def L2034W : Fin 6 → PInt := rad2W L2034Cert

theorem L2034W_le : ∀ i, (L2034Cert.wq i).toQ ≤ (L2034W i).toQ := rad2W_le _

theorem L2034W_nonneg : ∀ i, 0 ≤ (L2034Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2034Wq i).toQ := by fin_cases i <;> norm_num [L2034Wq, QR.toQ]
  exact h

theorem L2034Shape : L2034Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2034Hlo : ∀ i, ((L2034Lo i).toQ : ℝ) ≤ ((L2034Cq i).toQ : ℝ) := by
  intro i
  have h : (L2034Lo i).toQ ≤ (L2034Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2034Hhi : ∀ i, ((L2034Cq i).toQ : ℝ) ≤ ((L2034Hi i).toQ : ℝ) := by
  intro i
  have h : (L2034Cq i).toQ ≤ (L2034Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2034Hwlo : ∀ i, ((L2034Cq i).toQ : ℝ) - ((L2034Lo i).toQ : ℝ) ≤ ((L2034Wq i).toQ : ℝ) := by
  intro i
  have h : (L2034Cq i).toQ - (L2034Lo i).toQ ≤ (L2034Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2034Hwhi : ∀ i, ((L2034Hi i).toQ : ℝ) - ((L2034Cq i).toQ : ℝ) ≤ ((L2034Wq i).toQ : ℝ) := by
  intro i
  have h : (L2034Hi i).toQ - (L2034Cq i).toQ ≤ (L2034Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2034Ctx : NLCtx L2034Cert :=
  mkCtx L2034Cert L2034Hlo L2034Hhi L2034Hwlo L2034Hwhi

/-- **The packed terminal accepts `L2034`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2034Term : pCheckTerm L2034W L2034Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2034TermPos : ∀ x ∈ L2034Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2034Ctx) L2034W_le L2034W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2034Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2034Shape pshapes_len)
    L2034Shape hpos hfoldPS L2034Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2034Bank {x : Fin 6 → ℝ} (hx : x ∈ L2034Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2034TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2035 -/

def L2035Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L2035Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2035Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2035Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2035Cert : NLICert6 := mkRad2Cert L2035Lo L2035Hi L2035Cq L2035Wq

def L2035W : Fin 6 → PInt := rad2W L2035Cert

theorem L2035W_le : ∀ i, (L2035Cert.wq i).toQ ≤ (L2035W i).toQ := rad2W_le _

theorem L2035W_nonneg : ∀ i, 0 ≤ (L2035Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2035Wq i).toQ := by fin_cases i <;> norm_num [L2035Wq, QR.toQ]
  exact h

theorem L2035Shape : L2035Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2035Hlo : ∀ i, ((L2035Lo i).toQ : ℝ) ≤ ((L2035Cq i).toQ : ℝ) := by
  intro i
  have h : (L2035Lo i).toQ ≤ (L2035Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2035Hhi : ∀ i, ((L2035Cq i).toQ : ℝ) ≤ ((L2035Hi i).toQ : ℝ) := by
  intro i
  have h : (L2035Cq i).toQ ≤ (L2035Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2035Hwlo : ∀ i, ((L2035Cq i).toQ : ℝ) - ((L2035Lo i).toQ : ℝ) ≤ ((L2035Wq i).toQ : ℝ) := by
  intro i
  have h : (L2035Cq i).toQ - (L2035Lo i).toQ ≤ (L2035Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2035Hwhi : ∀ i, ((L2035Hi i).toQ : ℝ) - ((L2035Cq i).toQ : ℝ) ≤ ((L2035Wq i).toQ : ℝ) := by
  intro i
  have h : (L2035Hi i).toQ - (L2035Cq i).toQ ≤ (L2035Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2035Ctx : NLCtx L2035Cert :=
  mkCtx L2035Cert L2035Hlo L2035Hhi L2035Hwlo L2035Hwhi

/-- **The packed terminal accepts `L2035`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2035Term : pCheckTerm L2035W L2035Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2035TermPos : ∀ x ∈ L2035Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2035Ctx) L2035W_le L2035W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2035Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2035Shape pshapes_len)
    L2035Shape hpos hfoldPS L2035Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2035Bank {x : Fin 6 → ℝ} (hx : x ∈ L2035Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2035TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2036 -/

def L2036Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2036Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2036Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2036Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2036Cert : NLICert6 := mkRad2Cert L2036Lo L2036Hi L2036Cq L2036Wq

def L2036W : Fin 6 → PInt := rad2W L2036Cert

theorem L2036W_le : ∀ i, (L2036Cert.wq i).toQ ≤ (L2036W i).toQ := rad2W_le _

theorem L2036W_nonneg : ∀ i, 0 ≤ (L2036Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2036Wq i).toQ := by fin_cases i <;> norm_num [L2036Wq, QR.toQ]
  exact h

theorem L2036Shape : L2036Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2036Hlo : ∀ i, ((L2036Lo i).toQ : ℝ) ≤ ((L2036Cq i).toQ : ℝ) := by
  intro i
  have h : (L2036Lo i).toQ ≤ (L2036Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2036Hhi : ∀ i, ((L2036Cq i).toQ : ℝ) ≤ ((L2036Hi i).toQ : ℝ) := by
  intro i
  have h : (L2036Cq i).toQ ≤ (L2036Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2036Hwlo : ∀ i, ((L2036Cq i).toQ : ℝ) - ((L2036Lo i).toQ : ℝ) ≤ ((L2036Wq i).toQ : ℝ) := by
  intro i
  have h : (L2036Cq i).toQ - (L2036Lo i).toQ ≤ (L2036Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2036Hwhi : ∀ i, ((L2036Hi i).toQ : ℝ) - ((L2036Cq i).toQ : ℝ) ≤ ((L2036Wq i).toQ : ℝ) := by
  intro i
  have h : (L2036Hi i).toQ - (L2036Cq i).toQ ≤ (L2036Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2036Ctx : NLCtx L2036Cert :=
  mkCtx L2036Cert L2036Hlo L2036Hhi L2036Hwlo L2036Hwhi

/-- **The packed terminal accepts `L2036`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2036Term : pCheckTerm L2036W L2036Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2036TermPos : ∀ x ∈ L2036Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2036Ctx) L2036W_le L2036W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2036Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2036Shape pshapes_len)
    L2036Shape hpos hfoldPS L2036Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2036Bank {x : Fin 6 → ℝ} (hx : x ∈ L2036Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2036TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2037 -/

def L2037Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L2037Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2037Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2037Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2037Cert : NLICert6 := mkRad2Cert L2037Lo L2037Hi L2037Cq L2037Wq

def L2037W : Fin 6 → PInt := rad2W L2037Cert

theorem L2037W_le : ∀ i, (L2037Cert.wq i).toQ ≤ (L2037W i).toQ := rad2W_le _

theorem L2037W_nonneg : ∀ i, 0 ≤ (L2037Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2037Wq i).toQ := by fin_cases i <;> norm_num [L2037Wq, QR.toQ]
  exact h

theorem L2037Shape : L2037Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2037Hlo : ∀ i, ((L2037Lo i).toQ : ℝ) ≤ ((L2037Cq i).toQ : ℝ) := by
  intro i
  have h : (L2037Lo i).toQ ≤ (L2037Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2037Hhi : ∀ i, ((L2037Cq i).toQ : ℝ) ≤ ((L2037Hi i).toQ : ℝ) := by
  intro i
  have h : (L2037Cq i).toQ ≤ (L2037Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2037Hwlo : ∀ i, ((L2037Cq i).toQ : ℝ) - ((L2037Lo i).toQ : ℝ) ≤ ((L2037Wq i).toQ : ℝ) := by
  intro i
  have h : (L2037Cq i).toQ - (L2037Lo i).toQ ≤ (L2037Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2037Hwhi : ∀ i, ((L2037Hi i).toQ : ℝ) - ((L2037Cq i).toQ : ℝ) ≤ ((L2037Wq i).toQ : ℝ) := by
  intro i
  have h : (L2037Hi i).toQ - (L2037Cq i).toQ ≤ (L2037Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2037Ctx : NLCtx L2037Cert :=
  mkCtx L2037Cert L2037Hlo L2037Hhi L2037Hwlo L2037Hwhi

/-- **The packed terminal accepts `L2037`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2037Term : pCheckTerm L2037W L2037Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2037TermPos : ∀ x ∈ L2037Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2037Ctx) L2037W_le L2037W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2037Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2037Shape pshapes_len)
    L2037Shape hpos hfoldPS L2037Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2037Bank {x : Fin 6 → ℝ} (hx : x ∈ L2037Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2037TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2038 -/

def L2038Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2038Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2038Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2038Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2038Cert : NLICert6 := mkRad2Cert L2038Lo L2038Hi L2038Cq L2038Wq

def L2038W : Fin 6 → PInt := rad2W L2038Cert

theorem L2038W_le : ∀ i, (L2038Cert.wq i).toQ ≤ (L2038W i).toQ := rad2W_le _

theorem L2038W_nonneg : ∀ i, 0 ≤ (L2038Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2038Wq i).toQ := by fin_cases i <;> norm_num [L2038Wq, QR.toQ]
  exact h

theorem L2038Shape : L2038Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2038Hlo : ∀ i, ((L2038Lo i).toQ : ℝ) ≤ ((L2038Cq i).toQ : ℝ) := by
  intro i
  have h : (L2038Lo i).toQ ≤ (L2038Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2038Hhi : ∀ i, ((L2038Cq i).toQ : ℝ) ≤ ((L2038Hi i).toQ : ℝ) := by
  intro i
  have h : (L2038Cq i).toQ ≤ (L2038Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2038Hwlo : ∀ i, ((L2038Cq i).toQ : ℝ) - ((L2038Lo i).toQ : ℝ) ≤ ((L2038Wq i).toQ : ℝ) := by
  intro i
  have h : (L2038Cq i).toQ - (L2038Lo i).toQ ≤ (L2038Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2038Hwhi : ∀ i, ((L2038Hi i).toQ : ℝ) - ((L2038Cq i).toQ : ℝ) ≤ ((L2038Wq i).toQ : ℝ) := by
  intro i
  have h : (L2038Hi i).toQ - (L2038Cq i).toQ ≤ (L2038Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2038Ctx : NLCtx L2038Cert :=
  mkCtx L2038Cert L2038Hlo L2038Hhi L2038Hwlo L2038Hwhi

/-- **The packed terminal accepts `L2038`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2038Term : pCheckTerm L2038W L2038Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2038TermPos : ∀ x ∈ L2038Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2038Ctx) L2038W_le L2038W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2038Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2038Shape pshapes_len)
    L2038Shape hpos hfoldPS L2038Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2038Bank {x : Fin 6 → ℝ} (hx : x ∈ L2038Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2038TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2039 -/

def L2039Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2039Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2039Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2039Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2039Cert : NLICert6 := mkRad2Cert L2039Lo L2039Hi L2039Cq L2039Wq

def L2039W : Fin 6 → PInt := rad2W L2039Cert

theorem L2039W_le : ∀ i, (L2039Cert.wq i).toQ ≤ (L2039W i).toQ := rad2W_le _

theorem L2039W_nonneg : ∀ i, 0 ≤ (L2039Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2039Wq i).toQ := by fin_cases i <;> norm_num [L2039Wq, QR.toQ]
  exact h

theorem L2039Shape : L2039Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2039Hlo : ∀ i, ((L2039Lo i).toQ : ℝ) ≤ ((L2039Cq i).toQ : ℝ) := by
  intro i
  have h : (L2039Lo i).toQ ≤ (L2039Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2039Hhi : ∀ i, ((L2039Cq i).toQ : ℝ) ≤ ((L2039Hi i).toQ : ℝ) := by
  intro i
  have h : (L2039Cq i).toQ ≤ (L2039Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2039Hwlo : ∀ i, ((L2039Cq i).toQ : ℝ) - ((L2039Lo i).toQ : ℝ) ≤ ((L2039Wq i).toQ : ℝ) := by
  intro i
  have h : (L2039Cq i).toQ - (L2039Lo i).toQ ≤ (L2039Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2039Hwhi : ∀ i, ((L2039Hi i).toQ : ℝ) - ((L2039Cq i).toQ : ℝ) ≤ ((L2039Wq i).toQ : ℝ) := by
  intro i
  have h : (L2039Hi i).toQ - (L2039Cq i).toQ ≤ (L2039Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2039Ctx : NLCtx L2039Cert :=
  mkCtx L2039Cert L2039Hlo L2039Hhi L2039Hwlo L2039Hwhi

/-- **The packed terminal accepts `L2039`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2039Term : pCheckTerm L2039W L2039Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2039TermPos : ∀ x ∈ L2039Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2039Ctx) L2039W_le L2039W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2039Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2039Shape pshapes_len)
    L2039Shape hpos hfoldPS L2039Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2039Bank {x : Fin 6 → ℝ} (hx : x ∈ L2039Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2039TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2040 -/

def L2040Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2040Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2040Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2040Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2040Cert : NLICert6 := mkRad2Cert L2040Lo L2040Hi L2040Cq L2040Wq

def L2040W : Fin 6 → PInt := rad2W L2040Cert

theorem L2040W_le : ∀ i, (L2040Cert.wq i).toQ ≤ (L2040W i).toQ := rad2W_le _

theorem L2040W_nonneg : ∀ i, 0 ≤ (L2040Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2040Wq i).toQ := by fin_cases i <;> norm_num [L2040Wq, QR.toQ]
  exact h

theorem L2040Shape : L2040Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2040Hlo : ∀ i, ((L2040Lo i).toQ : ℝ) ≤ ((L2040Cq i).toQ : ℝ) := by
  intro i
  have h : (L2040Lo i).toQ ≤ (L2040Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2040Hhi : ∀ i, ((L2040Cq i).toQ : ℝ) ≤ ((L2040Hi i).toQ : ℝ) := by
  intro i
  have h : (L2040Cq i).toQ ≤ (L2040Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2040Hwlo : ∀ i, ((L2040Cq i).toQ : ℝ) - ((L2040Lo i).toQ : ℝ) ≤ ((L2040Wq i).toQ : ℝ) := by
  intro i
  have h : (L2040Cq i).toQ - (L2040Lo i).toQ ≤ (L2040Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2040Hwhi : ∀ i, ((L2040Hi i).toQ : ℝ) - ((L2040Cq i).toQ : ℝ) ≤ ((L2040Wq i).toQ : ℝ) := by
  intro i
  have h : (L2040Hi i).toQ - (L2040Cq i).toQ ≤ (L2040Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2040Ctx : NLCtx L2040Cert :=
  mkCtx L2040Cert L2040Hlo L2040Hhi L2040Hwlo L2040Hwhi

/-- **The packed terminal accepts `L2040`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2040Term : pCheckTerm L2040W L2040Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2040TermPos : ∀ x ∈ L2040Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2040Ctx) L2040W_le L2040W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2040Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2040Shape pshapes_len)
    L2040Shape hpos hfoldPS L2040Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2040Bank {x : Fin 6 → ℝ} (hx : x ∈ L2040Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2040TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2041 -/

def L2041Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L2041Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2041Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2041Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2041Cert : NLICert6 := mkRad2Cert L2041Lo L2041Hi L2041Cq L2041Wq

def L2041W : Fin 6 → PInt := rad2W L2041Cert

theorem L2041W_le : ∀ i, (L2041Cert.wq i).toQ ≤ (L2041W i).toQ := rad2W_le _

theorem L2041W_nonneg : ∀ i, 0 ≤ (L2041Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2041Wq i).toQ := by fin_cases i <;> norm_num [L2041Wq, QR.toQ]
  exact h

theorem L2041Shape : L2041Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2041Hlo : ∀ i, ((L2041Lo i).toQ : ℝ) ≤ ((L2041Cq i).toQ : ℝ) := by
  intro i
  have h : (L2041Lo i).toQ ≤ (L2041Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2041Hhi : ∀ i, ((L2041Cq i).toQ : ℝ) ≤ ((L2041Hi i).toQ : ℝ) := by
  intro i
  have h : (L2041Cq i).toQ ≤ (L2041Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2041Hwlo : ∀ i, ((L2041Cq i).toQ : ℝ) - ((L2041Lo i).toQ : ℝ) ≤ ((L2041Wq i).toQ : ℝ) := by
  intro i
  have h : (L2041Cq i).toQ - (L2041Lo i).toQ ≤ (L2041Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2041Hwhi : ∀ i, ((L2041Hi i).toQ : ℝ) - ((L2041Cq i).toQ : ℝ) ≤ ((L2041Wq i).toQ : ℝ) := by
  intro i
  have h : (L2041Hi i).toQ - (L2041Cq i).toQ ≤ (L2041Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2041Ctx : NLCtx L2041Cert :=
  mkCtx L2041Cert L2041Hlo L2041Hhi L2041Hwlo L2041Hwhi

/-- **The packed terminal accepts `L2041`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2041Term : pCheckTerm L2041W L2041Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2041TermPos : ∀ x ∈ L2041Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2041Ctx) L2041W_le L2041W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2041Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2041Shape pshapes_len)
    L2041Shape hpos hfoldPS L2041Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2041Bank {x : Fin 6 → ℝ} (hx : x ∈ L2041Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2041TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2042 -/

def L2042Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2042Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2042Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2042Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2042Cert : NLICert6 := mkRad2Cert L2042Lo L2042Hi L2042Cq L2042Wq

def L2042W : Fin 6 → PInt := rad2W L2042Cert

theorem L2042W_le : ∀ i, (L2042Cert.wq i).toQ ≤ (L2042W i).toQ := rad2W_le _

theorem L2042W_nonneg : ∀ i, 0 ≤ (L2042Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2042Wq i).toQ := by fin_cases i <;> norm_num [L2042Wq, QR.toQ]
  exact h

theorem L2042Shape : L2042Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2042Hlo : ∀ i, ((L2042Lo i).toQ : ℝ) ≤ ((L2042Cq i).toQ : ℝ) := by
  intro i
  have h : (L2042Lo i).toQ ≤ (L2042Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2042Hhi : ∀ i, ((L2042Cq i).toQ : ℝ) ≤ ((L2042Hi i).toQ : ℝ) := by
  intro i
  have h : (L2042Cq i).toQ ≤ (L2042Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2042Hwlo : ∀ i, ((L2042Cq i).toQ : ℝ) - ((L2042Lo i).toQ : ℝ) ≤ ((L2042Wq i).toQ : ℝ) := by
  intro i
  have h : (L2042Cq i).toQ - (L2042Lo i).toQ ≤ (L2042Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2042Hwhi : ∀ i, ((L2042Hi i).toQ : ℝ) - ((L2042Cq i).toQ : ℝ) ≤ ((L2042Wq i).toQ : ℝ) := by
  intro i
  have h : (L2042Hi i).toQ - (L2042Cq i).toQ ≤ (L2042Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2042Ctx : NLCtx L2042Cert :=
  mkCtx L2042Cert L2042Hlo L2042Hhi L2042Hwlo L2042Hwhi

/-- **The packed terminal accepts `L2042`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2042Term : pCheckTerm L2042W L2042Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2042TermPos : ∀ x ∈ L2042Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2042Ctx) L2042W_le L2042W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2042Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2042Shape pshapes_len)
    L2042Shape hpos hfoldPS L2042Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2042Bank {x : Fin 6 → ℝ} (hx : x ∈ L2042Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2042TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2043 -/

def L2043Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2043Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2043Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2043Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2043Cert : NLICert6 := mkRad2Cert L2043Lo L2043Hi L2043Cq L2043Wq

def L2043W : Fin 6 → PInt := rad2W L2043Cert

theorem L2043W_le : ∀ i, (L2043Cert.wq i).toQ ≤ (L2043W i).toQ := rad2W_le _

theorem L2043W_nonneg : ∀ i, 0 ≤ (L2043Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2043Wq i).toQ := by fin_cases i <;> norm_num [L2043Wq, QR.toQ]
  exact h

theorem L2043Shape : L2043Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2043Hlo : ∀ i, ((L2043Lo i).toQ : ℝ) ≤ ((L2043Cq i).toQ : ℝ) := by
  intro i
  have h : (L2043Lo i).toQ ≤ (L2043Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2043Hhi : ∀ i, ((L2043Cq i).toQ : ℝ) ≤ ((L2043Hi i).toQ : ℝ) := by
  intro i
  have h : (L2043Cq i).toQ ≤ (L2043Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2043Hwlo : ∀ i, ((L2043Cq i).toQ : ℝ) - ((L2043Lo i).toQ : ℝ) ≤ ((L2043Wq i).toQ : ℝ) := by
  intro i
  have h : (L2043Cq i).toQ - (L2043Lo i).toQ ≤ (L2043Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2043Hwhi : ∀ i, ((L2043Hi i).toQ : ℝ) - ((L2043Cq i).toQ : ℝ) ≤ ((L2043Wq i).toQ : ℝ) := by
  intro i
  have h : (L2043Hi i).toQ - (L2043Cq i).toQ ≤ (L2043Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2043Ctx : NLCtx L2043Cert :=
  mkCtx L2043Cert L2043Hlo L2043Hhi L2043Hwlo L2043Hwhi

/-- **The packed terminal accepts `L2043`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2043Term : pCheckTerm L2043W L2043Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2043TermPos : ∀ x ∈ L2043Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2043Ctx) L2043W_le L2043W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2043Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2043Shape pshapes_len)
    L2043Shape hpos hfoldPS L2043Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2043Bank {x : Fin 6 → ℝ} (hx : x ∈ L2043Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2043TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2044 -/

def L2044Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2044Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2044Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2044Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2044Cert : NLICert6 := mkRad2Cert L2044Lo L2044Hi L2044Cq L2044Wq

def L2044W : Fin 6 → PInt := rad2W L2044Cert

theorem L2044W_le : ∀ i, (L2044Cert.wq i).toQ ≤ (L2044W i).toQ := rad2W_le _

theorem L2044W_nonneg : ∀ i, 0 ≤ (L2044Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2044Wq i).toQ := by fin_cases i <;> norm_num [L2044Wq, QR.toQ]
  exact h

theorem L2044Shape : L2044Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2044Hlo : ∀ i, ((L2044Lo i).toQ : ℝ) ≤ ((L2044Cq i).toQ : ℝ) := by
  intro i
  have h : (L2044Lo i).toQ ≤ (L2044Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2044Hhi : ∀ i, ((L2044Cq i).toQ : ℝ) ≤ ((L2044Hi i).toQ : ℝ) := by
  intro i
  have h : (L2044Cq i).toQ ≤ (L2044Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2044Hwlo : ∀ i, ((L2044Cq i).toQ : ℝ) - ((L2044Lo i).toQ : ℝ) ≤ ((L2044Wq i).toQ : ℝ) := by
  intro i
  have h : (L2044Cq i).toQ - (L2044Lo i).toQ ≤ (L2044Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2044Hwhi : ∀ i, ((L2044Hi i).toQ : ℝ) - ((L2044Cq i).toQ : ℝ) ≤ ((L2044Wq i).toQ : ℝ) := by
  intro i
  have h : (L2044Hi i).toQ - (L2044Cq i).toQ ≤ (L2044Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2044Ctx : NLCtx L2044Cert :=
  mkCtx L2044Cert L2044Hlo L2044Hhi L2044Hwlo L2044Hwhi

/-- **The packed terminal accepts `L2044`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2044Term : pCheckTerm L2044W L2044Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2044TermPos : ∀ x ∈ L2044Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2044Ctx) L2044W_le L2044W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2044Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2044Shape pshapes_len)
    L2044Shape hpos hfoldPS L2044Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2044Bank {x : Fin 6 → ℝ} (hx : x ∈ L2044Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2044TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2045 -/

def L2045Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2045Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2045Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2045Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2045Cert : NLICert6 := mkRad2Cert L2045Lo L2045Hi L2045Cq L2045Wq

def L2045W : Fin 6 → PInt := rad2W L2045Cert

theorem L2045W_le : ∀ i, (L2045Cert.wq i).toQ ≤ (L2045W i).toQ := rad2W_le _

theorem L2045W_nonneg : ∀ i, 0 ≤ (L2045Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2045Wq i).toQ := by fin_cases i <;> norm_num [L2045Wq, QR.toQ]
  exact h

theorem L2045Shape : L2045Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2045Hlo : ∀ i, ((L2045Lo i).toQ : ℝ) ≤ ((L2045Cq i).toQ : ℝ) := by
  intro i
  have h : (L2045Lo i).toQ ≤ (L2045Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2045Hhi : ∀ i, ((L2045Cq i).toQ : ℝ) ≤ ((L2045Hi i).toQ : ℝ) := by
  intro i
  have h : (L2045Cq i).toQ ≤ (L2045Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2045Hwlo : ∀ i, ((L2045Cq i).toQ : ℝ) - ((L2045Lo i).toQ : ℝ) ≤ ((L2045Wq i).toQ : ℝ) := by
  intro i
  have h : (L2045Cq i).toQ - (L2045Lo i).toQ ≤ (L2045Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2045Hwhi : ∀ i, ((L2045Hi i).toQ : ℝ) - ((L2045Cq i).toQ : ℝ) ≤ ((L2045Wq i).toQ : ℝ) := by
  intro i
  have h : (L2045Hi i).toQ - (L2045Cq i).toQ ≤ (L2045Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2045Ctx : NLCtx L2045Cert :=
  mkCtx L2045Cert L2045Hlo L2045Hhi L2045Hwlo L2045Hwhi

/-- **The packed terminal accepts `L2045`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2045Term : pCheckTerm L2045W L2045Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2045TermPos : ∀ x ∈ L2045Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2045Ctx) L2045W_le L2045W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2045Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2045Shape pshapes_len)
    L2045Shape hpos hfoldPS L2045Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2045Bank {x : Fin 6 → ℝ} (hx : x ∈ L2045Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2045TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2046 -/

def L2046Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2046Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2046Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2046Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2046Cert : NLICert6 := mkRad2Cert L2046Lo L2046Hi L2046Cq L2046Wq

def L2046W : Fin 6 → PInt := rad2W L2046Cert

theorem L2046W_le : ∀ i, (L2046Cert.wq i).toQ ≤ (L2046W i).toQ := rad2W_le _

theorem L2046W_nonneg : ∀ i, 0 ≤ (L2046Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2046Wq i).toQ := by fin_cases i <;> norm_num [L2046Wq, QR.toQ]
  exact h

theorem L2046Shape : L2046Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2046Hlo : ∀ i, ((L2046Lo i).toQ : ℝ) ≤ ((L2046Cq i).toQ : ℝ) := by
  intro i
  have h : (L2046Lo i).toQ ≤ (L2046Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2046Hhi : ∀ i, ((L2046Cq i).toQ : ℝ) ≤ ((L2046Hi i).toQ : ℝ) := by
  intro i
  have h : (L2046Cq i).toQ ≤ (L2046Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2046Hwlo : ∀ i, ((L2046Cq i).toQ : ℝ) - ((L2046Lo i).toQ : ℝ) ≤ ((L2046Wq i).toQ : ℝ) := by
  intro i
  have h : (L2046Cq i).toQ - (L2046Lo i).toQ ≤ (L2046Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2046Hwhi : ∀ i, ((L2046Hi i).toQ : ℝ) - ((L2046Cq i).toQ : ℝ) ≤ ((L2046Wq i).toQ : ℝ) := by
  intro i
  have h : (L2046Hi i).toQ - (L2046Cq i).toQ ≤ (L2046Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2046Ctx : NLCtx L2046Cert :=
  mkCtx L2046Cert L2046Hlo L2046Hhi L2046Hwlo L2046Hwhi

/-- **The packed terminal accepts `L2046`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2046Term : pCheckTerm L2046W L2046Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2046TermPos : ∀ x ∈ L2046Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2046Ctx) L2046W_le L2046W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2046Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2046Shape pshapes_len)
    L2046Shape hpos hfoldPS L2046Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2046Bank {x : Fin 6 → ℝ} (hx : x ∈ L2046Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2046TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2047 -/

def L2047Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2047Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2047Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2047Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2047Cert : NLICert6 := mkRad2Cert L2047Lo L2047Hi L2047Cq L2047Wq

def L2047W : Fin 6 → PInt := rad2W L2047Cert

theorem L2047W_le : ∀ i, (L2047Cert.wq i).toQ ≤ (L2047W i).toQ := rad2W_le _

theorem L2047W_nonneg : ∀ i, 0 ≤ (L2047Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2047Wq i).toQ := by fin_cases i <;> norm_num [L2047Wq, QR.toQ]
  exact h

theorem L2047Shape : L2047Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2047Hlo : ∀ i, ((L2047Lo i).toQ : ℝ) ≤ ((L2047Cq i).toQ : ℝ) := by
  intro i
  have h : (L2047Lo i).toQ ≤ (L2047Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2047Hhi : ∀ i, ((L2047Cq i).toQ : ℝ) ≤ ((L2047Hi i).toQ : ℝ) := by
  intro i
  have h : (L2047Cq i).toQ ≤ (L2047Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2047Hwlo : ∀ i, ((L2047Cq i).toQ : ℝ) - ((L2047Lo i).toQ : ℝ) ≤ ((L2047Wq i).toQ : ℝ) := by
  intro i
  have h : (L2047Cq i).toQ - (L2047Lo i).toQ ≤ (L2047Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2047Hwhi : ∀ i, ((L2047Hi i).toQ : ℝ) - ((L2047Cq i).toQ : ℝ) ≤ ((L2047Wq i).toQ : ℝ) := by
  intro i
  have h : (L2047Hi i).toQ - (L2047Cq i).toQ ≤ (L2047Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2047Ctx : NLCtx L2047Cert :=
  mkCtx L2047Cert L2047Hlo L2047Hhi L2047Hwlo L2047Hwhi

/-- **The packed terminal accepts `L2047`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2047Term : pCheckTerm L2047W L2047Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2047TermPos : ∀ x ∈ L2047Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2047Ctx) L2047W_le L2047W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2047Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2047Shape pshapes_len)
    L2047Shape hpos hfoldPS L2047Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2047Bank {x : Fin 6 → ℝ} (hx : x ∈ L2047Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2047TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
