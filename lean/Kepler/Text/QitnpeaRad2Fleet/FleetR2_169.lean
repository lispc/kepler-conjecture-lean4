/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_169 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2704 -/

def L2704Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2704Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2704Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2704Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2704Cert : NLICert6 := mkRad2Cert L2704Lo L2704Hi L2704Cq L2704Wq

def L2704W : Fin 6 → PInt := rad2W L2704Cert

theorem L2704W_le : ∀ i, (L2704Cert.wq i).toQ ≤ (L2704W i).toQ := rad2W_le _

theorem L2704W_nonneg : ∀ i, 0 ≤ (L2704Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2704Wq i).toQ := by fin_cases i <;> norm_num [L2704Wq, QR.toQ]
  exact h

theorem L2704Shape : L2704Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2704Hlo : ∀ i, ((L2704Lo i).toQ : ℝ) ≤ ((L2704Cq i).toQ : ℝ) := by
  intro i
  have h : (L2704Lo i).toQ ≤ (L2704Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2704Hhi : ∀ i, ((L2704Cq i).toQ : ℝ) ≤ ((L2704Hi i).toQ : ℝ) := by
  intro i
  have h : (L2704Cq i).toQ ≤ (L2704Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2704Hwlo : ∀ i, ((L2704Cq i).toQ : ℝ) - ((L2704Lo i).toQ : ℝ) ≤ ((L2704Wq i).toQ : ℝ) := by
  intro i
  have h : (L2704Cq i).toQ - (L2704Lo i).toQ ≤ (L2704Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2704Hwhi : ∀ i, ((L2704Hi i).toQ : ℝ) - ((L2704Cq i).toQ : ℝ) ≤ ((L2704Wq i).toQ : ℝ) := by
  intro i
  have h : (L2704Hi i).toQ - (L2704Cq i).toQ ≤ (L2704Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2704Ctx : NLCtx L2704Cert :=
  mkCtx L2704Cert L2704Hlo L2704Hhi L2704Hwlo L2704Hwhi

/-- **The packed terminal accepts `L2704`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2704Term : pCheckTerm L2704W L2704Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2704TermPos : ∀ x ∈ L2704Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2704Ctx) L2704W_le L2704W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2704Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2704Shape pshapes_len)
    L2704Shape hpos hfoldPS L2704Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2704Bank {x : Fin 6 → ℝ} (hx : x ∈ L2704Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2704TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2705 -/

def L2705Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2705Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2705Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(237661 : Int), 99999⟩]
def L2705Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2705Cert : NLICert6 := mkRad2Cert L2705Lo L2705Hi L2705Cq L2705Wq

def L2705W : Fin 6 → PInt := rad2W L2705Cert

theorem L2705W_le : ∀ i, (L2705Cert.wq i).toQ ≤ (L2705W i).toQ := rad2W_le _

theorem L2705W_nonneg : ∀ i, 0 ≤ (L2705Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2705Wq i).toQ := by fin_cases i <;> norm_num [L2705Wq, QR.toQ]
  exact h

theorem L2705Shape : L2705Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2705Hlo : ∀ i, ((L2705Lo i).toQ : ℝ) ≤ ((L2705Cq i).toQ : ℝ) := by
  intro i
  have h : (L2705Lo i).toQ ≤ (L2705Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2705Hhi : ∀ i, ((L2705Cq i).toQ : ℝ) ≤ ((L2705Hi i).toQ : ℝ) := by
  intro i
  have h : (L2705Cq i).toQ ≤ (L2705Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2705Hwlo : ∀ i, ((L2705Cq i).toQ : ℝ) - ((L2705Lo i).toQ : ℝ) ≤ ((L2705Wq i).toQ : ℝ) := by
  intro i
  have h : (L2705Cq i).toQ - (L2705Lo i).toQ ≤ (L2705Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2705Hwhi : ∀ i, ((L2705Hi i).toQ : ℝ) - ((L2705Cq i).toQ : ℝ) ≤ ((L2705Wq i).toQ : ℝ) := by
  intro i
  have h : (L2705Hi i).toQ - (L2705Cq i).toQ ≤ (L2705Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2705Ctx : NLCtx L2705Cert :=
  mkCtx L2705Cert L2705Hlo L2705Hhi L2705Hwlo L2705Hwhi

/-- **The packed terminal accepts `L2705`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2705Term : pCheckTerm L2705W L2705Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2705TermPos : ∀ x ∈ L2705Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2705Ctx) L2705W_le L2705W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2705Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2705Shape pshapes_len)
    L2705Shape hpos hfoldPS L2705Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2705Bank {x : Fin 6 → ℝ} (hx : x ∈ L2705Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2705TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2706 -/

def L2706Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2706Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2706Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(48691 : Int), 19999⟩]
def L2706Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2706Cert : NLICert6 := mkRad2Cert L2706Lo L2706Hi L2706Cq L2706Wq

def L2706W : Fin 6 → PInt := rad2W L2706Cert

theorem L2706W_le : ∀ i, (L2706Cert.wq i).toQ ≤ (L2706W i).toQ := rad2W_le _

theorem L2706W_nonneg : ∀ i, 0 ≤ (L2706Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2706Wq i).toQ := by fin_cases i <;> norm_num [L2706Wq, QR.toQ]
  exact h

theorem L2706Shape : L2706Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2706Hlo : ∀ i, ((L2706Lo i).toQ : ℝ) ≤ ((L2706Cq i).toQ : ℝ) := by
  intro i
  have h : (L2706Lo i).toQ ≤ (L2706Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2706Hhi : ∀ i, ((L2706Cq i).toQ : ℝ) ≤ ((L2706Hi i).toQ : ℝ) := by
  intro i
  have h : (L2706Cq i).toQ ≤ (L2706Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2706Hwlo : ∀ i, ((L2706Cq i).toQ : ℝ) - ((L2706Lo i).toQ : ℝ) ≤ ((L2706Wq i).toQ : ℝ) := by
  intro i
  have h : (L2706Cq i).toQ - (L2706Lo i).toQ ≤ (L2706Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2706Hwhi : ∀ i, ((L2706Hi i).toQ : ℝ) - ((L2706Cq i).toQ : ℝ) ≤ ((L2706Wq i).toQ : ℝ) := by
  intro i
  have h : (L2706Hi i).toQ - (L2706Cq i).toQ ≤ (L2706Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2706Ctx : NLCtx L2706Cert :=
  mkCtx L2706Cert L2706Hlo L2706Hhi L2706Hwlo L2706Hwhi

/-- **The packed terminal accepts `L2706`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2706Term : pCheckTerm L2706W L2706Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2706TermPos : ∀ x ∈ L2706Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2706Ctx) L2706W_le L2706W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2706Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2706Shape pshapes_len)
    L2706Shape hpos hfoldPS L2706Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2706Bank {x : Fin 6 → ℝ} (hx : x ∈ L2706Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2706TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2707 -/

def L2707Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2707Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L2707Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2707Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2707Cert : NLICert6 := mkRad2Cert L2707Lo L2707Hi L2707Cq L2707Wq

def L2707W : Fin 6 → PInt := rad2W L2707Cert

theorem L2707W_le : ∀ i, (L2707Cert.wq i).toQ ≤ (L2707W i).toQ := rad2W_le _

theorem L2707W_nonneg : ∀ i, 0 ≤ (L2707Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2707Wq i).toQ := by fin_cases i <;> norm_num [L2707Wq, QR.toQ]
  exact h

theorem L2707Shape : L2707Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2707Hlo : ∀ i, ((L2707Lo i).toQ : ℝ) ≤ ((L2707Cq i).toQ : ℝ) := by
  intro i
  have h : (L2707Lo i).toQ ≤ (L2707Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2707Hhi : ∀ i, ((L2707Cq i).toQ : ℝ) ≤ ((L2707Hi i).toQ : ℝ) := by
  intro i
  have h : (L2707Cq i).toQ ≤ (L2707Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2707Hwlo : ∀ i, ((L2707Cq i).toQ : ℝ) - ((L2707Lo i).toQ : ℝ) ≤ ((L2707Wq i).toQ : ℝ) := by
  intro i
  have h : (L2707Cq i).toQ - (L2707Lo i).toQ ≤ (L2707Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2707Hwhi : ∀ i, ((L2707Hi i).toQ : ℝ) - ((L2707Cq i).toQ : ℝ) ≤ ((L2707Wq i).toQ : ℝ) := by
  intro i
  have h : (L2707Hi i).toQ - (L2707Cq i).toQ ≤ (L2707Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2707Ctx : NLCtx L2707Cert :=
  mkCtx L2707Cert L2707Hlo L2707Hhi L2707Hwlo L2707Hwhi

/-- **The packed terminal accepts `L2707`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2707Term : pCheckTerm L2707W L2707Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2707TermPos : ∀ x ∈ L2707Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2707Ctx) L2707W_le L2707W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2707Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2707Shape pshapes_len)
    L2707Shape hpos hfoldPS L2707Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2707Bank {x : Fin 6 → ℝ} (hx : x ∈ L2707Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2707TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2708 -/

def L2708Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2708Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2708Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2708Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2708Cert : NLICert6 := mkRad2Cert L2708Lo L2708Hi L2708Cq L2708Wq

def L2708W : Fin 6 → PInt := rad2W L2708Cert

theorem L2708W_le : ∀ i, (L2708Cert.wq i).toQ ≤ (L2708W i).toQ := rad2W_le _

theorem L2708W_nonneg : ∀ i, 0 ≤ (L2708Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2708Wq i).toQ := by fin_cases i <;> norm_num [L2708Wq, QR.toQ]
  exact h

theorem L2708Shape : L2708Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2708Hlo : ∀ i, ((L2708Lo i).toQ : ℝ) ≤ ((L2708Cq i).toQ : ℝ) := by
  intro i
  have h : (L2708Lo i).toQ ≤ (L2708Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2708Hhi : ∀ i, ((L2708Cq i).toQ : ℝ) ≤ ((L2708Hi i).toQ : ℝ) := by
  intro i
  have h : (L2708Cq i).toQ ≤ (L2708Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2708Hwlo : ∀ i, ((L2708Cq i).toQ : ℝ) - ((L2708Lo i).toQ : ℝ) ≤ ((L2708Wq i).toQ : ℝ) := by
  intro i
  have h : (L2708Cq i).toQ - (L2708Lo i).toQ ≤ (L2708Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2708Hwhi : ∀ i, ((L2708Hi i).toQ : ℝ) - ((L2708Cq i).toQ : ℝ) ≤ ((L2708Wq i).toQ : ℝ) := by
  intro i
  have h : (L2708Hi i).toQ - (L2708Cq i).toQ ≤ (L2708Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2708Ctx : NLCtx L2708Cert :=
  mkCtx L2708Cert L2708Hlo L2708Hhi L2708Hwlo L2708Hwhi

/-- **The packed terminal accepts `L2708`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2708Term : pCheckTerm L2708W L2708Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2708TermPos : ∀ x ∈ L2708Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2708Ctx) L2708W_le L2708W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2708Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2708Shape pshapes_len)
    L2708Shape hpos hfoldPS L2708Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2708Bank {x : Fin 6 → ℝ} (hx : x ∈ L2708Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2708TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2709 -/

def L2709Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2709Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2709Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(237661 : Int), 99999⟩]
def L2709Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2709Cert : NLICert6 := mkRad2Cert L2709Lo L2709Hi L2709Cq L2709Wq

def L2709W : Fin 6 → PInt := rad2W L2709Cert

theorem L2709W_le : ∀ i, (L2709Cert.wq i).toQ ≤ (L2709W i).toQ := rad2W_le _

theorem L2709W_nonneg : ∀ i, 0 ≤ (L2709Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2709Wq i).toQ := by fin_cases i <;> norm_num [L2709Wq, QR.toQ]
  exact h

theorem L2709Shape : L2709Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2709Hlo : ∀ i, ((L2709Lo i).toQ : ℝ) ≤ ((L2709Cq i).toQ : ℝ) := by
  intro i
  have h : (L2709Lo i).toQ ≤ (L2709Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2709Hhi : ∀ i, ((L2709Cq i).toQ : ℝ) ≤ ((L2709Hi i).toQ : ℝ) := by
  intro i
  have h : (L2709Cq i).toQ ≤ (L2709Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2709Hwlo : ∀ i, ((L2709Cq i).toQ : ℝ) - ((L2709Lo i).toQ : ℝ) ≤ ((L2709Wq i).toQ : ℝ) := by
  intro i
  have h : (L2709Cq i).toQ - (L2709Lo i).toQ ≤ (L2709Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2709Hwhi : ∀ i, ((L2709Hi i).toQ : ℝ) - ((L2709Cq i).toQ : ℝ) ≤ ((L2709Wq i).toQ : ℝ) := by
  intro i
  have h : (L2709Hi i).toQ - (L2709Cq i).toQ ≤ (L2709Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2709Ctx : NLCtx L2709Cert :=
  mkCtx L2709Cert L2709Hlo L2709Hhi L2709Hwlo L2709Hwhi

/-- **The packed terminal accepts `L2709`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2709Term : pCheckTerm L2709W L2709Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2709TermPos : ∀ x ∈ L2709Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2709Ctx) L2709W_le L2709W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2709Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2709Shape pshapes_len)
    L2709Shape hpos hfoldPS L2709Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2709Bank {x : Fin 6 → ℝ} (hx : x ∈ L2709Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2709TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2710 -/

def L2710Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2710Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L2710Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2710Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2710Cert : NLICert6 := mkRad2Cert L2710Lo L2710Hi L2710Cq L2710Wq

def L2710W : Fin 6 → PInt := rad2W L2710Cert

theorem L2710W_le : ∀ i, (L2710Cert.wq i).toQ ≤ (L2710W i).toQ := rad2W_le _

theorem L2710W_nonneg : ∀ i, 0 ≤ (L2710Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2710Wq i).toQ := by fin_cases i <;> norm_num [L2710Wq, QR.toQ]
  exact h

theorem L2710Shape : L2710Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2710Hlo : ∀ i, ((L2710Lo i).toQ : ℝ) ≤ ((L2710Cq i).toQ : ℝ) := by
  intro i
  have h : (L2710Lo i).toQ ≤ (L2710Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2710Hhi : ∀ i, ((L2710Cq i).toQ : ℝ) ≤ ((L2710Hi i).toQ : ℝ) := by
  intro i
  have h : (L2710Cq i).toQ ≤ (L2710Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2710Hwlo : ∀ i, ((L2710Cq i).toQ : ℝ) - ((L2710Lo i).toQ : ℝ) ≤ ((L2710Wq i).toQ : ℝ) := by
  intro i
  have h : (L2710Cq i).toQ - (L2710Lo i).toQ ≤ (L2710Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2710Hwhi : ∀ i, ((L2710Hi i).toQ : ℝ) - ((L2710Cq i).toQ : ℝ) ≤ ((L2710Wq i).toQ : ℝ) := by
  intro i
  have h : (L2710Hi i).toQ - (L2710Cq i).toQ ≤ (L2710Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2710Ctx : NLCtx L2710Cert :=
  mkCtx L2710Cert L2710Hlo L2710Hhi L2710Hwlo L2710Hwhi

/-- **The packed terminal accepts `L2710`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2710Term : pCheckTerm L2710W L2710Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2710TermPos : ∀ x ∈ L2710Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2710Ctx) L2710W_le L2710W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2710Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2710Shape pshapes_len)
    L2710Shape hpos hfoldPS L2710Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2710Bank {x : Fin 6 → ℝ} (hx : x ∈ L2710Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2710TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2711 -/

def L2711Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2711Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2711Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(48691 : Int), 19999⟩]
def L2711Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2711Cert : NLICert6 := mkRad2Cert L2711Lo L2711Hi L2711Cq L2711Wq

def L2711W : Fin 6 → PInt := rad2W L2711Cert

theorem L2711W_le : ∀ i, (L2711Cert.wq i).toQ ≤ (L2711W i).toQ := rad2W_le _

theorem L2711W_nonneg : ∀ i, 0 ≤ (L2711Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2711Wq i).toQ := by fin_cases i <;> norm_num [L2711Wq, QR.toQ]
  exact h

theorem L2711Shape : L2711Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2711Hlo : ∀ i, ((L2711Lo i).toQ : ℝ) ≤ ((L2711Cq i).toQ : ℝ) := by
  intro i
  have h : (L2711Lo i).toQ ≤ (L2711Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2711Hhi : ∀ i, ((L2711Cq i).toQ : ℝ) ≤ ((L2711Hi i).toQ : ℝ) := by
  intro i
  have h : (L2711Cq i).toQ ≤ (L2711Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2711Hwlo : ∀ i, ((L2711Cq i).toQ : ℝ) - ((L2711Lo i).toQ : ℝ) ≤ ((L2711Wq i).toQ : ℝ) := by
  intro i
  have h : (L2711Cq i).toQ - (L2711Lo i).toQ ≤ (L2711Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2711Hwhi : ∀ i, ((L2711Hi i).toQ : ℝ) - ((L2711Cq i).toQ : ℝ) ≤ ((L2711Wq i).toQ : ℝ) := by
  intro i
  have h : (L2711Hi i).toQ - (L2711Cq i).toQ ≤ (L2711Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2711Ctx : NLCtx L2711Cert :=
  mkCtx L2711Cert L2711Hlo L2711Hhi L2711Hwlo L2711Hwhi

/-- **The packed terminal accepts `L2711`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2711Term : pCheckTerm L2711W L2711Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2711TermPos : ∀ x ∈ L2711Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2711Ctx) L2711W_le L2711W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2711Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2711Shape pshapes_len)
    L2711Shape hpos hfoldPS L2711Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2711Bank {x : Fin 6 → ℝ} (hx : x ∈ L2711Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2711TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2712 -/

def L2712Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2712Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2712Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(237661 : Int), 99999⟩]
def L2712Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2712Cert : NLICert6 := mkRad2Cert L2712Lo L2712Hi L2712Cq L2712Wq

def L2712W : Fin 6 → PInt := rad2W L2712Cert

theorem L2712W_le : ∀ i, (L2712Cert.wq i).toQ ≤ (L2712W i).toQ := rad2W_le _

theorem L2712W_nonneg : ∀ i, 0 ≤ (L2712Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2712Wq i).toQ := by fin_cases i <;> norm_num [L2712Wq, QR.toQ]
  exact h

theorem L2712Shape : L2712Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2712Hlo : ∀ i, ((L2712Lo i).toQ : ℝ) ≤ ((L2712Cq i).toQ : ℝ) := by
  intro i
  have h : (L2712Lo i).toQ ≤ (L2712Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2712Hhi : ∀ i, ((L2712Cq i).toQ : ℝ) ≤ ((L2712Hi i).toQ : ℝ) := by
  intro i
  have h : (L2712Cq i).toQ ≤ (L2712Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2712Hwlo : ∀ i, ((L2712Cq i).toQ : ℝ) - ((L2712Lo i).toQ : ℝ) ≤ ((L2712Wq i).toQ : ℝ) := by
  intro i
  have h : (L2712Cq i).toQ - (L2712Lo i).toQ ≤ (L2712Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2712Hwhi : ∀ i, ((L2712Hi i).toQ : ℝ) - ((L2712Cq i).toQ : ℝ) ≤ ((L2712Wq i).toQ : ℝ) := by
  intro i
  have h : (L2712Hi i).toQ - (L2712Cq i).toQ ≤ (L2712Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2712Ctx : NLCtx L2712Cert :=
  mkCtx L2712Cert L2712Hlo L2712Hhi L2712Hwlo L2712Hwhi

/-- **The packed terminal accepts `L2712`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2712Term : pCheckTerm L2712W L2712Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2712TermPos : ∀ x ∈ L2712Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2712Ctx) L2712W_le L2712W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2712Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2712Shape pshapes_len)
    L2712Shape hpos hfoldPS L2712Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2712Bank {x : Fin 6 → ℝ} (hx : x ∈ L2712Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2712TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2713 -/

def L2713Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2713Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L2713Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2713Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2713Cert : NLICert6 := mkRad2Cert L2713Lo L2713Hi L2713Cq L2713Wq

def L2713W : Fin 6 → PInt := rad2W L2713Cert

theorem L2713W_le : ∀ i, (L2713Cert.wq i).toQ ≤ (L2713W i).toQ := rad2W_le _

theorem L2713W_nonneg : ∀ i, 0 ≤ (L2713Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2713Wq i).toQ := by fin_cases i <;> norm_num [L2713Wq, QR.toQ]
  exact h

theorem L2713Shape : L2713Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2713Hlo : ∀ i, ((L2713Lo i).toQ : ℝ) ≤ ((L2713Cq i).toQ : ℝ) := by
  intro i
  have h : (L2713Lo i).toQ ≤ (L2713Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2713Hhi : ∀ i, ((L2713Cq i).toQ : ℝ) ≤ ((L2713Hi i).toQ : ℝ) := by
  intro i
  have h : (L2713Cq i).toQ ≤ (L2713Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2713Hwlo : ∀ i, ((L2713Cq i).toQ : ℝ) - ((L2713Lo i).toQ : ℝ) ≤ ((L2713Wq i).toQ : ℝ) := by
  intro i
  have h : (L2713Cq i).toQ - (L2713Lo i).toQ ≤ (L2713Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2713Hwhi : ∀ i, ((L2713Hi i).toQ : ℝ) - ((L2713Cq i).toQ : ℝ) ≤ ((L2713Wq i).toQ : ℝ) := by
  intro i
  have h : (L2713Hi i).toQ - (L2713Cq i).toQ ≤ (L2713Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2713Ctx : NLCtx L2713Cert :=
  mkCtx L2713Cert L2713Hlo L2713Hhi L2713Hwlo L2713Hwhi

/-- **The packed terminal accepts `L2713`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2713Term : pCheckTerm L2713W L2713Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2713TermPos : ∀ x ∈ L2713Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2713Ctx) L2713W_le L2713W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2713Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2713Shape pshapes_len)
    L2713Shape hpos hfoldPS L2713Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2713Bank {x : Fin 6 → ℝ} (hx : x ∈ L2713Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2713TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2714 -/

def L2714Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2714Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2714Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(48691 : Int), 19999⟩]
def L2714Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2714Cert : NLICert6 := mkRad2Cert L2714Lo L2714Hi L2714Cq L2714Wq

def L2714W : Fin 6 → PInt := rad2W L2714Cert

theorem L2714W_le : ∀ i, (L2714Cert.wq i).toQ ≤ (L2714W i).toQ := rad2W_le _

theorem L2714W_nonneg : ∀ i, 0 ≤ (L2714Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2714Wq i).toQ := by fin_cases i <;> norm_num [L2714Wq, QR.toQ]
  exact h

theorem L2714Shape : L2714Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2714Hlo : ∀ i, ((L2714Lo i).toQ : ℝ) ≤ ((L2714Cq i).toQ : ℝ) := by
  intro i
  have h : (L2714Lo i).toQ ≤ (L2714Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2714Hhi : ∀ i, ((L2714Cq i).toQ : ℝ) ≤ ((L2714Hi i).toQ : ℝ) := by
  intro i
  have h : (L2714Cq i).toQ ≤ (L2714Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2714Hwlo : ∀ i, ((L2714Cq i).toQ : ℝ) - ((L2714Lo i).toQ : ℝ) ≤ ((L2714Wq i).toQ : ℝ) := by
  intro i
  have h : (L2714Cq i).toQ - (L2714Lo i).toQ ≤ (L2714Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2714Hwhi : ∀ i, ((L2714Hi i).toQ : ℝ) - ((L2714Cq i).toQ : ℝ) ≤ ((L2714Wq i).toQ : ℝ) := by
  intro i
  have h : (L2714Hi i).toQ - (L2714Cq i).toQ ≤ (L2714Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2714Ctx : NLCtx L2714Cert :=
  mkCtx L2714Cert L2714Hlo L2714Hhi L2714Hwlo L2714Hwhi

/-- **The packed terminal accepts `L2714`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2714Term : pCheckTerm L2714W L2714Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2714TermPos : ∀ x ∈ L2714Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2714Ctx) L2714W_le L2714W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2714Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2714Shape pshapes_len)
    L2714Shape hpos hfoldPS L2714Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2714Bank {x : Fin 6 → ℝ} (hx : x ∈ L2714Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2714TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2715 -/

def L2715Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2715Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2715Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2715Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2715Cert : NLICert6 := mkRad2Cert L2715Lo L2715Hi L2715Cq L2715Wq

def L2715W : Fin 6 → PInt := rad2W L2715Cert

theorem L2715W_le : ∀ i, (L2715Cert.wq i).toQ ≤ (L2715W i).toQ := rad2W_le _

theorem L2715W_nonneg : ∀ i, 0 ≤ (L2715Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2715Wq i).toQ := by fin_cases i <;> norm_num [L2715Wq, QR.toQ]
  exact h

theorem L2715Shape : L2715Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2715Hlo : ∀ i, ((L2715Lo i).toQ : ℝ) ≤ ((L2715Cq i).toQ : ℝ) := by
  intro i
  have h : (L2715Lo i).toQ ≤ (L2715Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2715Hhi : ∀ i, ((L2715Cq i).toQ : ℝ) ≤ ((L2715Hi i).toQ : ℝ) := by
  intro i
  have h : (L2715Cq i).toQ ≤ (L2715Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2715Hwlo : ∀ i, ((L2715Cq i).toQ : ℝ) - ((L2715Lo i).toQ : ℝ) ≤ ((L2715Wq i).toQ : ℝ) := by
  intro i
  have h : (L2715Cq i).toQ - (L2715Lo i).toQ ≤ (L2715Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2715Hwhi : ∀ i, ((L2715Hi i).toQ : ℝ) - ((L2715Cq i).toQ : ℝ) ≤ ((L2715Wq i).toQ : ℝ) := by
  intro i
  have h : (L2715Hi i).toQ - (L2715Cq i).toQ ≤ (L2715Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2715Ctx : NLCtx L2715Cert :=
  mkCtx L2715Cert L2715Hlo L2715Hhi L2715Hwlo L2715Hwhi

/-- **The packed terminal accepts `L2715`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2715Term : pCheckTerm L2715W L2715Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2715TermPos : ∀ x ∈ L2715Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2715Ctx) L2715W_le L2715W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2715Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2715Shape pshapes_len)
    L2715Shape hpos hfoldPS L2715Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2715Bank {x : Fin 6 → ℝ} (hx : x ∈ L2715Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2715TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2716 -/

def L2716Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2716Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2716Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2716Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2716Cert : NLICert6 := mkRad2Cert L2716Lo L2716Hi L2716Cq L2716Wq

def L2716W : Fin 6 → PInt := rad2W L2716Cert

theorem L2716W_le : ∀ i, (L2716Cert.wq i).toQ ≤ (L2716W i).toQ := rad2W_le _

theorem L2716W_nonneg : ∀ i, 0 ≤ (L2716Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2716Wq i).toQ := by fin_cases i <;> norm_num [L2716Wq, QR.toQ]
  exact h

theorem L2716Shape : L2716Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2716Hlo : ∀ i, ((L2716Lo i).toQ : ℝ) ≤ ((L2716Cq i).toQ : ℝ) := by
  intro i
  have h : (L2716Lo i).toQ ≤ (L2716Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2716Hhi : ∀ i, ((L2716Cq i).toQ : ℝ) ≤ ((L2716Hi i).toQ : ℝ) := by
  intro i
  have h : (L2716Cq i).toQ ≤ (L2716Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2716Hwlo : ∀ i, ((L2716Cq i).toQ : ℝ) - ((L2716Lo i).toQ : ℝ) ≤ ((L2716Wq i).toQ : ℝ) := by
  intro i
  have h : (L2716Cq i).toQ - (L2716Lo i).toQ ≤ (L2716Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2716Hwhi : ∀ i, ((L2716Hi i).toQ : ℝ) - ((L2716Cq i).toQ : ℝ) ≤ ((L2716Wq i).toQ : ℝ) := by
  intro i
  have h : (L2716Hi i).toQ - (L2716Cq i).toQ ≤ (L2716Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2716Ctx : NLCtx L2716Cert :=
  mkCtx L2716Cert L2716Hlo L2716Hhi L2716Hwlo L2716Hwhi

/-- **The packed terminal accepts `L2716`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2716Term : pCheckTerm L2716W L2716Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2716TermPos : ∀ x ∈ L2716Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2716Ctx) L2716W_le L2716W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2716Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2716Shape pshapes_len)
    L2716Shape hpos hfoldPS L2716Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2716Bank {x : Fin 6 → ℝ} (hx : x ∈ L2716Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2716TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2717 -/

def L2717Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2717Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2717Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2717Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2717Cert : NLICert6 := mkRad2Cert L2717Lo L2717Hi L2717Cq L2717Wq

def L2717W : Fin 6 → PInt := rad2W L2717Cert

theorem L2717W_le : ∀ i, (L2717Cert.wq i).toQ ≤ (L2717W i).toQ := rad2W_le _

theorem L2717W_nonneg : ∀ i, 0 ≤ (L2717Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2717Wq i).toQ := by fin_cases i <;> norm_num [L2717Wq, QR.toQ]
  exact h

theorem L2717Shape : L2717Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2717Hlo : ∀ i, ((L2717Lo i).toQ : ℝ) ≤ ((L2717Cq i).toQ : ℝ) := by
  intro i
  have h : (L2717Lo i).toQ ≤ (L2717Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2717Hhi : ∀ i, ((L2717Cq i).toQ : ℝ) ≤ ((L2717Hi i).toQ : ℝ) := by
  intro i
  have h : (L2717Cq i).toQ ≤ (L2717Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2717Hwlo : ∀ i, ((L2717Cq i).toQ : ℝ) - ((L2717Lo i).toQ : ℝ) ≤ ((L2717Wq i).toQ : ℝ) := by
  intro i
  have h : (L2717Cq i).toQ - (L2717Lo i).toQ ≤ (L2717Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2717Hwhi : ∀ i, ((L2717Hi i).toQ : ℝ) - ((L2717Cq i).toQ : ℝ) ≤ ((L2717Wq i).toQ : ℝ) := by
  intro i
  have h : (L2717Hi i).toQ - (L2717Cq i).toQ ≤ (L2717Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2717Ctx : NLCtx L2717Cert :=
  mkCtx L2717Cert L2717Hlo L2717Hhi L2717Hwlo L2717Hwhi

/-- **The packed terminal accepts `L2717`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2717Term : pCheckTerm L2717W L2717Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2717TermPos : ∀ x ∈ L2717Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2717Ctx) L2717W_le L2717W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2717Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2717Shape pshapes_len)
    L2717Shape hpos hfoldPS L2717Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2717Bank {x : Fin 6 → ℝ} (hx : x ∈ L2717Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2717TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2718 -/

def L2718Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2718Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2718Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2718Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2718Cert : NLICert6 := mkRad2Cert L2718Lo L2718Hi L2718Cq L2718Wq

def L2718W : Fin 6 → PInt := rad2W L2718Cert

theorem L2718W_le : ∀ i, (L2718Cert.wq i).toQ ≤ (L2718W i).toQ := rad2W_le _

theorem L2718W_nonneg : ∀ i, 0 ≤ (L2718Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2718Wq i).toQ := by fin_cases i <;> norm_num [L2718Wq, QR.toQ]
  exact h

theorem L2718Shape : L2718Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2718Hlo : ∀ i, ((L2718Lo i).toQ : ℝ) ≤ ((L2718Cq i).toQ : ℝ) := by
  intro i
  have h : (L2718Lo i).toQ ≤ (L2718Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2718Hhi : ∀ i, ((L2718Cq i).toQ : ℝ) ≤ ((L2718Hi i).toQ : ℝ) := by
  intro i
  have h : (L2718Cq i).toQ ≤ (L2718Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2718Hwlo : ∀ i, ((L2718Cq i).toQ : ℝ) - ((L2718Lo i).toQ : ℝ) ≤ ((L2718Wq i).toQ : ℝ) := by
  intro i
  have h : (L2718Cq i).toQ - (L2718Lo i).toQ ≤ (L2718Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2718Hwhi : ∀ i, ((L2718Hi i).toQ : ℝ) - ((L2718Cq i).toQ : ℝ) ≤ ((L2718Wq i).toQ : ℝ) := by
  intro i
  have h : (L2718Hi i).toQ - (L2718Cq i).toQ ≤ (L2718Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2718Ctx : NLCtx L2718Cert :=
  mkCtx L2718Cert L2718Hlo L2718Hhi L2718Hwlo L2718Hwhi

/-- **The packed terminal accepts `L2718`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2718Term : pCheckTerm L2718W L2718Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2718TermPos : ∀ x ∈ L2718Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2718Ctx) L2718W_le L2718W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2718Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2718Shape pshapes_len)
    L2718Shape hpos hfoldPS L2718Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2718Bank {x : Fin 6 → ℝ} (hx : x ∈ L2718Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2718TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2719 -/

def L2719Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2719Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2719Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2719Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2719Cert : NLICert6 := mkRad2Cert L2719Lo L2719Hi L2719Cq L2719Wq

def L2719W : Fin 6 → PInt := rad2W L2719Cert

theorem L2719W_le : ∀ i, (L2719Cert.wq i).toQ ≤ (L2719W i).toQ := rad2W_le _

theorem L2719W_nonneg : ∀ i, 0 ≤ (L2719Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2719Wq i).toQ := by fin_cases i <;> norm_num [L2719Wq, QR.toQ]
  exact h

theorem L2719Shape : L2719Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2719Hlo : ∀ i, ((L2719Lo i).toQ : ℝ) ≤ ((L2719Cq i).toQ : ℝ) := by
  intro i
  have h : (L2719Lo i).toQ ≤ (L2719Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2719Hhi : ∀ i, ((L2719Cq i).toQ : ℝ) ≤ ((L2719Hi i).toQ : ℝ) := by
  intro i
  have h : (L2719Cq i).toQ ≤ (L2719Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2719Hwlo : ∀ i, ((L2719Cq i).toQ : ℝ) - ((L2719Lo i).toQ : ℝ) ≤ ((L2719Wq i).toQ : ℝ) := by
  intro i
  have h : (L2719Cq i).toQ - (L2719Lo i).toQ ≤ (L2719Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2719Hwhi : ∀ i, ((L2719Hi i).toQ : ℝ) - ((L2719Cq i).toQ : ℝ) ≤ ((L2719Wq i).toQ : ℝ) := by
  intro i
  have h : (L2719Hi i).toQ - (L2719Cq i).toQ ≤ (L2719Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2719Ctx : NLCtx L2719Cert :=
  mkCtx L2719Cert L2719Hlo L2719Hhi L2719Hwlo L2719Hwhi

/-- **The packed terminal accepts `L2719`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2719Term : pCheckTerm L2719W L2719Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2719TermPos : ∀ x ∈ L2719Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2719Ctx) L2719W_le L2719W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2719Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2719Shape pshapes_len)
    L2719Shape hpos hfoldPS L2719Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2719Bank {x : Fin 6 → ℝ} (hx : x ∈ L2719Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2719TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
