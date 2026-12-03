/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_124 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1984 -/

def L1984Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1984Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1984Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1984Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1984Cert : NLICert6 := mkRad2Cert L1984Lo L1984Hi L1984Cq L1984Wq

def L1984W : Fin 6 → PInt := rad2W L1984Cert

theorem L1984W_le : ∀ i, (L1984Cert.wq i).toQ ≤ (L1984W i).toQ := rad2W_le _

theorem L1984W_nonneg : ∀ i, 0 ≤ (L1984Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1984Wq i).toQ := by fin_cases i <;> norm_num [L1984Wq, QR.toQ]
  exact h

theorem L1984Shape : L1984Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1984Hlo : ∀ i, ((L1984Lo i).toQ : ℝ) ≤ ((L1984Cq i).toQ : ℝ) := by
  intro i
  have h : (L1984Lo i).toQ ≤ (L1984Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1984Hhi : ∀ i, ((L1984Cq i).toQ : ℝ) ≤ ((L1984Hi i).toQ : ℝ) := by
  intro i
  have h : (L1984Cq i).toQ ≤ (L1984Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1984Hwlo : ∀ i, ((L1984Cq i).toQ : ℝ) - ((L1984Lo i).toQ : ℝ) ≤ ((L1984Wq i).toQ : ℝ) := by
  intro i
  have h : (L1984Cq i).toQ - (L1984Lo i).toQ ≤ (L1984Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1984Hwhi : ∀ i, ((L1984Hi i).toQ : ℝ) - ((L1984Cq i).toQ : ℝ) ≤ ((L1984Wq i).toQ : ℝ) := by
  intro i
  have h : (L1984Hi i).toQ - (L1984Cq i).toQ ≤ (L1984Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1984Ctx : NLCtx L1984Cert :=
  mkCtx L1984Cert L1984Hlo L1984Hhi L1984Hwlo L1984Hwhi

/-- **The packed terminal accepts `L1984`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1984Term : pCheckTerm L1984W L1984Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1984TermPos : ∀ x ∈ L1984Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1984Ctx) L1984W_le L1984W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1984Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1984Shape pshapes_len)
    L1984Shape hpos hfoldPS L1984Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1984Bank {x : Fin 6 → ℝ} (hx : x ∈ L1984Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1984TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1985 -/

def L1985Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1985Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1985Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1985Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1985Cert : NLICert6 := mkRad2Cert L1985Lo L1985Hi L1985Cq L1985Wq

def L1985W : Fin 6 → PInt := rad2W L1985Cert

theorem L1985W_le : ∀ i, (L1985Cert.wq i).toQ ≤ (L1985W i).toQ := rad2W_le _

theorem L1985W_nonneg : ∀ i, 0 ≤ (L1985Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1985Wq i).toQ := by fin_cases i <;> norm_num [L1985Wq, QR.toQ]
  exact h

theorem L1985Shape : L1985Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1985Hlo : ∀ i, ((L1985Lo i).toQ : ℝ) ≤ ((L1985Cq i).toQ : ℝ) := by
  intro i
  have h : (L1985Lo i).toQ ≤ (L1985Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1985Hhi : ∀ i, ((L1985Cq i).toQ : ℝ) ≤ ((L1985Hi i).toQ : ℝ) := by
  intro i
  have h : (L1985Cq i).toQ ≤ (L1985Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1985Hwlo : ∀ i, ((L1985Cq i).toQ : ℝ) - ((L1985Lo i).toQ : ℝ) ≤ ((L1985Wq i).toQ : ℝ) := by
  intro i
  have h : (L1985Cq i).toQ - (L1985Lo i).toQ ≤ (L1985Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1985Hwhi : ∀ i, ((L1985Hi i).toQ : ℝ) - ((L1985Cq i).toQ : ℝ) ≤ ((L1985Wq i).toQ : ℝ) := by
  intro i
  have h : (L1985Hi i).toQ - (L1985Cq i).toQ ≤ (L1985Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1985Ctx : NLCtx L1985Cert :=
  mkCtx L1985Cert L1985Hlo L1985Hhi L1985Hwlo L1985Hwhi

/-- **The packed terminal accepts `L1985`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1985Term : pCheckTerm L1985W L1985Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1985TermPos : ∀ x ∈ L1985Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1985Ctx) L1985W_le L1985W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1985Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1985Shape pshapes_len)
    L1985Shape hpos hfoldPS L1985Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1985Bank {x : Fin 6 → ℝ} (hx : x ∈ L1985Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1985TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1986 -/

def L1986Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1986Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1986Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1986Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1986Cert : NLICert6 := mkRad2Cert L1986Lo L1986Hi L1986Cq L1986Wq

def L1986W : Fin 6 → PInt := rad2W L1986Cert

theorem L1986W_le : ∀ i, (L1986Cert.wq i).toQ ≤ (L1986W i).toQ := rad2W_le _

theorem L1986W_nonneg : ∀ i, 0 ≤ (L1986Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1986Wq i).toQ := by fin_cases i <;> norm_num [L1986Wq, QR.toQ]
  exact h

theorem L1986Shape : L1986Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1986Hlo : ∀ i, ((L1986Lo i).toQ : ℝ) ≤ ((L1986Cq i).toQ : ℝ) := by
  intro i
  have h : (L1986Lo i).toQ ≤ (L1986Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1986Hhi : ∀ i, ((L1986Cq i).toQ : ℝ) ≤ ((L1986Hi i).toQ : ℝ) := by
  intro i
  have h : (L1986Cq i).toQ ≤ (L1986Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1986Hwlo : ∀ i, ((L1986Cq i).toQ : ℝ) - ((L1986Lo i).toQ : ℝ) ≤ ((L1986Wq i).toQ : ℝ) := by
  intro i
  have h : (L1986Cq i).toQ - (L1986Lo i).toQ ≤ (L1986Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1986Hwhi : ∀ i, ((L1986Hi i).toQ : ℝ) - ((L1986Cq i).toQ : ℝ) ≤ ((L1986Wq i).toQ : ℝ) := by
  intro i
  have h : (L1986Hi i).toQ - (L1986Cq i).toQ ≤ (L1986Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1986Ctx : NLCtx L1986Cert :=
  mkCtx L1986Cert L1986Hlo L1986Hhi L1986Hwlo L1986Hwhi

/-- **The packed terminal accepts `L1986`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1986Term : pCheckTerm L1986W L1986Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1986TermPos : ∀ x ∈ L1986Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1986Ctx) L1986W_le L1986W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1986Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1986Shape pshapes_len)
    L1986Shape hpos hfoldPS L1986Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1986Bank {x : Fin 6 → ℝ} (hx : x ∈ L1986Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1986TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1987 -/

def L1987Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1987Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1987Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1987Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1987Cert : NLICert6 := mkRad2Cert L1987Lo L1987Hi L1987Cq L1987Wq

def L1987W : Fin 6 → PInt := rad2W L1987Cert

theorem L1987W_le : ∀ i, (L1987Cert.wq i).toQ ≤ (L1987W i).toQ := rad2W_le _

theorem L1987W_nonneg : ∀ i, 0 ≤ (L1987Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1987Wq i).toQ := by fin_cases i <;> norm_num [L1987Wq, QR.toQ]
  exact h

theorem L1987Shape : L1987Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1987Hlo : ∀ i, ((L1987Lo i).toQ : ℝ) ≤ ((L1987Cq i).toQ : ℝ) := by
  intro i
  have h : (L1987Lo i).toQ ≤ (L1987Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1987Hhi : ∀ i, ((L1987Cq i).toQ : ℝ) ≤ ((L1987Hi i).toQ : ℝ) := by
  intro i
  have h : (L1987Cq i).toQ ≤ (L1987Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1987Hwlo : ∀ i, ((L1987Cq i).toQ : ℝ) - ((L1987Lo i).toQ : ℝ) ≤ ((L1987Wq i).toQ : ℝ) := by
  intro i
  have h : (L1987Cq i).toQ - (L1987Lo i).toQ ≤ (L1987Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1987Hwhi : ∀ i, ((L1987Hi i).toQ : ℝ) - ((L1987Cq i).toQ : ℝ) ≤ ((L1987Wq i).toQ : ℝ) := by
  intro i
  have h : (L1987Hi i).toQ - (L1987Cq i).toQ ≤ (L1987Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1987Ctx : NLCtx L1987Cert :=
  mkCtx L1987Cert L1987Hlo L1987Hhi L1987Hwlo L1987Hwhi

/-- **The packed terminal accepts `L1987`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1987Term : pCheckTerm L1987W L1987Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1987TermPos : ∀ x ∈ L1987Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1987Ctx) L1987W_le L1987W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1987Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1987Shape pshapes_len)
    L1987Shape hpos hfoldPS L1987Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1987Bank {x : Fin 6 → ℝ} (hx : x ∈ L1987Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1987TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1988 -/

def L1988Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1988Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1988Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1988Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1988Cert : NLICert6 := mkRad2Cert L1988Lo L1988Hi L1988Cq L1988Wq

def L1988W : Fin 6 → PInt := rad2W L1988Cert

theorem L1988W_le : ∀ i, (L1988Cert.wq i).toQ ≤ (L1988W i).toQ := rad2W_le _

theorem L1988W_nonneg : ∀ i, 0 ≤ (L1988Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1988Wq i).toQ := by fin_cases i <;> norm_num [L1988Wq, QR.toQ]
  exact h

theorem L1988Shape : L1988Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1988Hlo : ∀ i, ((L1988Lo i).toQ : ℝ) ≤ ((L1988Cq i).toQ : ℝ) := by
  intro i
  have h : (L1988Lo i).toQ ≤ (L1988Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1988Hhi : ∀ i, ((L1988Cq i).toQ : ℝ) ≤ ((L1988Hi i).toQ : ℝ) := by
  intro i
  have h : (L1988Cq i).toQ ≤ (L1988Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1988Hwlo : ∀ i, ((L1988Cq i).toQ : ℝ) - ((L1988Lo i).toQ : ℝ) ≤ ((L1988Wq i).toQ : ℝ) := by
  intro i
  have h : (L1988Cq i).toQ - (L1988Lo i).toQ ≤ (L1988Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1988Hwhi : ∀ i, ((L1988Hi i).toQ : ℝ) - ((L1988Cq i).toQ : ℝ) ≤ ((L1988Wq i).toQ : ℝ) := by
  intro i
  have h : (L1988Hi i).toQ - (L1988Cq i).toQ ≤ (L1988Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1988Ctx : NLCtx L1988Cert :=
  mkCtx L1988Cert L1988Hlo L1988Hhi L1988Hwlo L1988Hwhi

/-- **The packed terminal accepts `L1988`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1988Term : pCheckTerm L1988W L1988Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1988TermPos : ∀ x ∈ L1988Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1988Ctx) L1988W_le L1988W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1988Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1988Shape pshapes_len)
    L1988Shape hpos hfoldPS L1988Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1988Bank {x : Fin 6 → ℝ} (hx : x ∈ L1988Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1988TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1989 -/

def L1989Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1989Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1989Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1989Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1989Cert : NLICert6 := mkRad2Cert L1989Lo L1989Hi L1989Cq L1989Wq

def L1989W : Fin 6 → PInt := rad2W L1989Cert

theorem L1989W_le : ∀ i, (L1989Cert.wq i).toQ ≤ (L1989W i).toQ := rad2W_le _

theorem L1989W_nonneg : ∀ i, 0 ≤ (L1989Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1989Wq i).toQ := by fin_cases i <;> norm_num [L1989Wq, QR.toQ]
  exact h

theorem L1989Shape : L1989Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1989Hlo : ∀ i, ((L1989Lo i).toQ : ℝ) ≤ ((L1989Cq i).toQ : ℝ) := by
  intro i
  have h : (L1989Lo i).toQ ≤ (L1989Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1989Hhi : ∀ i, ((L1989Cq i).toQ : ℝ) ≤ ((L1989Hi i).toQ : ℝ) := by
  intro i
  have h : (L1989Cq i).toQ ≤ (L1989Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1989Hwlo : ∀ i, ((L1989Cq i).toQ : ℝ) - ((L1989Lo i).toQ : ℝ) ≤ ((L1989Wq i).toQ : ℝ) := by
  intro i
  have h : (L1989Cq i).toQ - (L1989Lo i).toQ ≤ (L1989Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1989Hwhi : ∀ i, ((L1989Hi i).toQ : ℝ) - ((L1989Cq i).toQ : ℝ) ≤ ((L1989Wq i).toQ : ℝ) := by
  intro i
  have h : (L1989Hi i).toQ - (L1989Cq i).toQ ≤ (L1989Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1989Ctx : NLCtx L1989Cert :=
  mkCtx L1989Cert L1989Hlo L1989Hhi L1989Hwlo L1989Hwhi

/-- **The packed terminal accepts `L1989`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1989Term : pCheckTerm L1989W L1989Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1989TermPos : ∀ x ∈ L1989Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1989Ctx) L1989W_le L1989W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1989Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1989Shape pshapes_len)
    L1989Shape hpos hfoldPS L1989Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1989Bank {x : Fin 6 → ℝ} (hx : x ∈ L1989Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1989TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1990 -/

def L1990Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1990Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1990Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1990Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1990Cert : NLICert6 := mkRad2Cert L1990Lo L1990Hi L1990Cq L1990Wq

def L1990W : Fin 6 → PInt := rad2W L1990Cert

theorem L1990W_le : ∀ i, (L1990Cert.wq i).toQ ≤ (L1990W i).toQ := rad2W_le _

theorem L1990W_nonneg : ∀ i, 0 ≤ (L1990Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1990Wq i).toQ := by fin_cases i <;> norm_num [L1990Wq, QR.toQ]
  exact h

theorem L1990Shape : L1990Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1990Hlo : ∀ i, ((L1990Lo i).toQ : ℝ) ≤ ((L1990Cq i).toQ : ℝ) := by
  intro i
  have h : (L1990Lo i).toQ ≤ (L1990Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1990Hhi : ∀ i, ((L1990Cq i).toQ : ℝ) ≤ ((L1990Hi i).toQ : ℝ) := by
  intro i
  have h : (L1990Cq i).toQ ≤ (L1990Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1990Hwlo : ∀ i, ((L1990Cq i).toQ : ℝ) - ((L1990Lo i).toQ : ℝ) ≤ ((L1990Wq i).toQ : ℝ) := by
  intro i
  have h : (L1990Cq i).toQ - (L1990Lo i).toQ ≤ (L1990Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1990Hwhi : ∀ i, ((L1990Hi i).toQ : ℝ) - ((L1990Cq i).toQ : ℝ) ≤ ((L1990Wq i).toQ : ℝ) := by
  intro i
  have h : (L1990Hi i).toQ - (L1990Cq i).toQ ≤ (L1990Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1990Ctx : NLCtx L1990Cert :=
  mkCtx L1990Cert L1990Hlo L1990Hhi L1990Hwlo L1990Hwhi

/-- **The packed terminal accepts `L1990`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1990Term : pCheckTerm L1990W L1990Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1990TermPos : ∀ x ∈ L1990Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1990Ctx) L1990W_le L1990W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1990Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1990Shape pshapes_len)
    L1990Shape hpos hfoldPS L1990Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1990Bank {x : Fin 6 → ℝ} (hx : x ∈ L1990Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1990TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1991 -/

def L1991Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1991Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1991Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1991Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1991Cert : NLICert6 := mkRad2Cert L1991Lo L1991Hi L1991Cq L1991Wq

def L1991W : Fin 6 → PInt := rad2W L1991Cert

theorem L1991W_le : ∀ i, (L1991Cert.wq i).toQ ≤ (L1991W i).toQ := rad2W_le _

theorem L1991W_nonneg : ∀ i, 0 ≤ (L1991Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1991Wq i).toQ := by fin_cases i <;> norm_num [L1991Wq, QR.toQ]
  exact h

theorem L1991Shape : L1991Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1991Hlo : ∀ i, ((L1991Lo i).toQ : ℝ) ≤ ((L1991Cq i).toQ : ℝ) := by
  intro i
  have h : (L1991Lo i).toQ ≤ (L1991Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1991Hhi : ∀ i, ((L1991Cq i).toQ : ℝ) ≤ ((L1991Hi i).toQ : ℝ) := by
  intro i
  have h : (L1991Cq i).toQ ≤ (L1991Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1991Hwlo : ∀ i, ((L1991Cq i).toQ : ℝ) - ((L1991Lo i).toQ : ℝ) ≤ ((L1991Wq i).toQ : ℝ) := by
  intro i
  have h : (L1991Cq i).toQ - (L1991Lo i).toQ ≤ (L1991Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1991Hwhi : ∀ i, ((L1991Hi i).toQ : ℝ) - ((L1991Cq i).toQ : ℝ) ≤ ((L1991Wq i).toQ : ℝ) := by
  intro i
  have h : (L1991Hi i).toQ - (L1991Cq i).toQ ≤ (L1991Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1991Ctx : NLCtx L1991Cert :=
  mkCtx L1991Cert L1991Hlo L1991Hhi L1991Hwlo L1991Hwhi

/-- **The packed terminal accepts `L1991`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1991Term : pCheckTerm L1991W L1991Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1991TermPos : ∀ x ∈ L1991Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1991Ctx) L1991W_le L1991W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1991Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1991Shape pshapes_len)
    L1991Shape hpos hfoldPS L1991Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1991Bank {x : Fin 6 → ℝ} (hx : x ∈ L1991Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1991TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1992 -/

def L1992Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1992Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1992Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1992Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1992Cert : NLICert6 := mkRad2Cert L1992Lo L1992Hi L1992Cq L1992Wq

def L1992W : Fin 6 → PInt := rad2W L1992Cert

theorem L1992W_le : ∀ i, (L1992Cert.wq i).toQ ≤ (L1992W i).toQ := rad2W_le _

theorem L1992W_nonneg : ∀ i, 0 ≤ (L1992Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1992Wq i).toQ := by fin_cases i <;> norm_num [L1992Wq, QR.toQ]
  exact h

theorem L1992Shape : L1992Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1992Hlo : ∀ i, ((L1992Lo i).toQ : ℝ) ≤ ((L1992Cq i).toQ : ℝ) := by
  intro i
  have h : (L1992Lo i).toQ ≤ (L1992Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1992Hhi : ∀ i, ((L1992Cq i).toQ : ℝ) ≤ ((L1992Hi i).toQ : ℝ) := by
  intro i
  have h : (L1992Cq i).toQ ≤ (L1992Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1992Hwlo : ∀ i, ((L1992Cq i).toQ : ℝ) - ((L1992Lo i).toQ : ℝ) ≤ ((L1992Wq i).toQ : ℝ) := by
  intro i
  have h : (L1992Cq i).toQ - (L1992Lo i).toQ ≤ (L1992Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1992Hwhi : ∀ i, ((L1992Hi i).toQ : ℝ) - ((L1992Cq i).toQ : ℝ) ≤ ((L1992Wq i).toQ : ℝ) := by
  intro i
  have h : (L1992Hi i).toQ - (L1992Cq i).toQ ≤ (L1992Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1992Ctx : NLCtx L1992Cert :=
  mkCtx L1992Cert L1992Hlo L1992Hhi L1992Hwlo L1992Hwhi

/-- **The packed terminal accepts `L1992`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1992Term : pCheckTerm L1992W L1992Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1992TermPos : ∀ x ∈ L1992Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1992Ctx) L1992W_le L1992W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1992Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1992Shape pshapes_len)
    L1992Shape hpos hfoldPS L1992Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1992Bank {x : Fin 6 → ℝ} (hx : x ∈ L1992Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1992TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1993 -/

def L1993Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1993Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1993Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1993Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1993Cert : NLICert6 := mkRad2Cert L1993Lo L1993Hi L1993Cq L1993Wq

def L1993W : Fin 6 → PInt := rad2W L1993Cert

theorem L1993W_le : ∀ i, (L1993Cert.wq i).toQ ≤ (L1993W i).toQ := rad2W_le _

theorem L1993W_nonneg : ∀ i, 0 ≤ (L1993Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1993Wq i).toQ := by fin_cases i <;> norm_num [L1993Wq, QR.toQ]
  exact h

theorem L1993Shape : L1993Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1993Hlo : ∀ i, ((L1993Lo i).toQ : ℝ) ≤ ((L1993Cq i).toQ : ℝ) := by
  intro i
  have h : (L1993Lo i).toQ ≤ (L1993Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1993Hhi : ∀ i, ((L1993Cq i).toQ : ℝ) ≤ ((L1993Hi i).toQ : ℝ) := by
  intro i
  have h : (L1993Cq i).toQ ≤ (L1993Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1993Hwlo : ∀ i, ((L1993Cq i).toQ : ℝ) - ((L1993Lo i).toQ : ℝ) ≤ ((L1993Wq i).toQ : ℝ) := by
  intro i
  have h : (L1993Cq i).toQ - (L1993Lo i).toQ ≤ (L1993Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1993Hwhi : ∀ i, ((L1993Hi i).toQ : ℝ) - ((L1993Cq i).toQ : ℝ) ≤ ((L1993Wq i).toQ : ℝ) := by
  intro i
  have h : (L1993Hi i).toQ - (L1993Cq i).toQ ≤ (L1993Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1993Ctx : NLCtx L1993Cert :=
  mkCtx L1993Cert L1993Hlo L1993Hhi L1993Hwlo L1993Hwhi

/-- **The packed terminal accepts `L1993`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1993Term : pCheckTerm L1993W L1993Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1993TermPos : ∀ x ∈ L1993Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1993Ctx) L1993W_le L1993W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1993Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1993Shape pshapes_len)
    L1993Shape hpos hfoldPS L1993Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1993Bank {x : Fin 6 → ℝ} (hx : x ∈ L1993Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1993TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1994 -/

def L1994Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1994Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1994Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1994Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1994Cert : NLICert6 := mkRad2Cert L1994Lo L1994Hi L1994Cq L1994Wq

def L1994W : Fin 6 → PInt := rad2W L1994Cert

theorem L1994W_le : ∀ i, (L1994Cert.wq i).toQ ≤ (L1994W i).toQ := rad2W_le _

theorem L1994W_nonneg : ∀ i, 0 ≤ (L1994Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1994Wq i).toQ := by fin_cases i <;> norm_num [L1994Wq, QR.toQ]
  exact h

theorem L1994Shape : L1994Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1994Hlo : ∀ i, ((L1994Lo i).toQ : ℝ) ≤ ((L1994Cq i).toQ : ℝ) := by
  intro i
  have h : (L1994Lo i).toQ ≤ (L1994Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1994Hhi : ∀ i, ((L1994Cq i).toQ : ℝ) ≤ ((L1994Hi i).toQ : ℝ) := by
  intro i
  have h : (L1994Cq i).toQ ≤ (L1994Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1994Hwlo : ∀ i, ((L1994Cq i).toQ : ℝ) - ((L1994Lo i).toQ : ℝ) ≤ ((L1994Wq i).toQ : ℝ) := by
  intro i
  have h : (L1994Cq i).toQ - (L1994Lo i).toQ ≤ (L1994Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1994Hwhi : ∀ i, ((L1994Hi i).toQ : ℝ) - ((L1994Cq i).toQ : ℝ) ≤ ((L1994Wq i).toQ : ℝ) := by
  intro i
  have h : (L1994Hi i).toQ - (L1994Cq i).toQ ≤ (L1994Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1994Ctx : NLCtx L1994Cert :=
  mkCtx L1994Cert L1994Hlo L1994Hhi L1994Hwlo L1994Hwhi

/-- **The packed terminal accepts `L1994`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1994Term : pCheckTerm L1994W L1994Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1994TermPos : ∀ x ∈ L1994Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1994Ctx) L1994W_le L1994W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1994Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1994Shape pshapes_len)
    L1994Shape hpos hfoldPS L1994Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1994Bank {x : Fin 6 → ℝ} (hx : x ∈ L1994Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1994TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1995 -/

def L1995Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1995Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1995Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1995Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1995Cert : NLICert6 := mkRad2Cert L1995Lo L1995Hi L1995Cq L1995Wq

def L1995W : Fin 6 → PInt := rad2W L1995Cert

theorem L1995W_le : ∀ i, (L1995Cert.wq i).toQ ≤ (L1995W i).toQ := rad2W_le _

theorem L1995W_nonneg : ∀ i, 0 ≤ (L1995Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1995Wq i).toQ := by fin_cases i <;> norm_num [L1995Wq, QR.toQ]
  exact h

theorem L1995Shape : L1995Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1995Hlo : ∀ i, ((L1995Lo i).toQ : ℝ) ≤ ((L1995Cq i).toQ : ℝ) := by
  intro i
  have h : (L1995Lo i).toQ ≤ (L1995Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1995Hhi : ∀ i, ((L1995Cq i).toQ : ℝ) ≤ ((L1995Hi i).toQ : ℝ) := by
  intro i
  have h : (L1995Cq i).toQ ≤ (L1995Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1995Hwlo : ∀ i, ((L1995Cq i).toQ : ℝ) - ((L1995Lo i).toQ : ℝ) ≤ ((L1995Wq i).toQ : ℝ) := by
  intro i
  have h : (L1995Cq i).toQ - (L1995Lo i).toQ ≤ (L1995Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1995Hwhi : ∀ i, ((L1995Hi i).toQ : ℝ) - ((L1995Cq i).toQ : ℝ) ≤ ((L1995Wq i).toQ : ℝ) := by
  intro i
  have h : (L1995Hi i).toQ - (L1995Cq i).toQ ≤ (L1995Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1995Ctx : NLCtx L1995Cert :=
  mkCtx L1995Cert L1995Hlo L1995Hhi L1995Hwlo L1995Hwhi

/-- **The packed terminal accepts `L1995`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1995Term : pCheckTerm L1995W L1995Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1995TermPos : ∀ x ∈ L1995Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1995Ctx) L1995W_le L1995W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1995Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1995Shape pshapes_len)
    L1995Shape hpos hfoldPS L1995Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1995Bank {x : Fin 6 → ℝ} (hx : x ∈ L1995Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1995TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1996 -/

def L1996Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1996Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1996Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1996Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1996Cert : NLICert6 := mkRad2Cert L1996Lo L1996Hi L1996Cq L1996Wq

def L1996W : Fin 6 → PInt := rad2W L1996Cert

theorem L1996W_le : ∀ i, (L1996Cert.wq i).toQ ≤ (L1996W i).toQ := rad2W_le _

theorem L1996W_nonneg : ∀ i, 0 ≤ (L1996Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1996Wq i).toQ := by fin_cases i <;> norm_num [L1996Wq, QR.toQ]
  exact h

theorem L1996Shape : L1996Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1996Hlo : ∀ i, ((L1996Lo i).toQ : ℝ) ≤ ((L1996Cq i).toQ : ℝ) := by
  intro i
  have h : (L1996Lo i).toQ ≤ (L1996Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1996Hhi : ∀ i, ((L1996Cq i).toQ : ℝ) ≤ ((L1996Hi i).toQ : ℝ) := by
  intro i
  have h : (L1996Cq i).toQ ≤ (L1996Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1996Hwlo : ∀ i, ((L1996Cq i).toQ : ℝ) - ((L1996Lo i).toQ : ℝ) ≤ ((L1996Wq i).toQ : ℝ) := by
  intro i
  have h : (L1996Cq i).toQ - (L1996Lo i).toQ ≤ (L1996Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1996Hwhi : ∀ i, ((L1996Hi i).toQ : ℝ) - ((L1996Cq i).toQ : ℝ) ≤ ((L1996Wq i).toQ : ℝ) := by
  intro i
  have h : (L1996Hi i).toQ - (L1996Cq i).toQ ≤ (L1996Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1996Ctx : NLCtx L1996Cert :=
  mkCtx L1996Cert L1996Hlo L1996Hhi L1996Hwlo L1996Hwhi

/-- **The packed terminal accepts `L1996`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1996Term : pCheckTerm L1996W L1996Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1996TermPos : ∀ x ∈ L1996Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1996Ctx) L1996W_le L1996W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1996Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1996Shape pshapes_len)
    L1996Shape hpos hfoldPS L1996Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1996Bank {x : Fin 6 → ℝ} (hx : x ∈ L1996Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1996TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1997 -/

def L1997Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1997Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1997Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1997Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1997Cert : NLICert6 := mkRad2Cert L1997Lo L1997Hi L1997Cq L1997Wq

def L1997W : Fin 6 → PInt := rad2W L1997Cert

theorem L1997W_le : ∀ i, (L1997Cert.wq i).toQ ≤ (L1997W i).toQ := rad2W_le _

theorem L1997W_nonneg : ∀ i, 0 ≤ (L1997Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1997Wq i).toQ := by fin_cases i <;> norm_num [L1997Wq, QR.toQ]
  exact h

theorem L1997Shape : L1997Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1997Hlo : ∀ i, ((L1997Lo i).toQ : ℝ) ≤ ((L1997Cq i).toQ : ℝ) := by
  intro i
  have h : (L1997Lo i).toQ ≤ (L1997Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1997Hhi : ∀ i, ((L1997Cq i).toQ : ℝ) ≤ ((L1997Hi i).toQ : ℝ) := by
  intro i
  have h : (L1997Cq i).toQ ≤ (L1997Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1997Hwlo : ∀ i, ((L1997Cq i).toQ : ℝ) - ((L1997Lo i).toQ : ℝ) ≤ ((L1997Wq i).toQ : ℝ) := by
  intro i
  have h : (L1997Cq i).toQ - (L1997Lo i).toQ ≤ (L1997Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1997Hwhi : ∀ i, ((L1997Hi i).toQ : ℝ) - ((L1997Cq i).toQ : ℝ) ≤ ((L1997Wq i).toQ : ℝ) := by
  intro i
  have h : (L1997Hi i).toQ - (L1997Cq i).toQ ≤ (L1997Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1997Ctx : NLCtx L1997Cert :=
  mkCtx L1997Cert L1997Hlo L1997Hhi L1997Hwlo L1997Hwhi

/-- **The packed terminal accepts `L1997`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1997Term : pCheckTerm L1997W L1997Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1997TermPos : ∀ x ∈ L1997Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1997Ctx) L1997W_le L1997W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1997Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1997Shape pshapes_len)
    L1997Shape hpos hfoldPS L1997Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1997Bank {x : Fin 6 → ℝ} (hx : x ∈ L1997Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1997TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1998 -/

def L1998Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1998Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1998Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1998Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1998Cert : NLICert6 := mkRad2Cert L1998Lo L1998Hi L1998Cq L1998Wq

def L1998W : Fin 6 → PInt := rad2W L1998Cert

theorem L1998W_le : ∀ i, (L1998Cert.wq i).toQ ≤ (L1998W i).toQ := rad2W_le _

theorem L1998W_nonneg : ∀ i, 0 ≤ (L1998Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1998Wq i).toQ := by fin_cases i <;> norm_num [L1998Wq, QR.toQ]
  exact h

theorem L1998Shape : L1998Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1998Hlo : ∀ i, ((L1998Lo i).toQ : ℝ) ≤ ((L1998Cq i).toQ : ℝ) := by
  intro i
  have h : (L1998Lo i).toQ ≤ (L1998Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1998Hhi : ∀ i, ((L1998Cq i).toQ : ℝ) ≤ ((L1998Hi i).toQ : ℝ) := by
  intro i
  have h : (L1998Cq i).toQ ≤ (L1998Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1998Hwlo : ∀ i, ((L1998Cq i).toQ : ℝ) - ((L1998Lo i).toQ : ℝ) ≤ ((L1998Wq i).toQ : ℝ) := by
  intro i
  have h : (L1998Cq i).toQ - (L1998Lo i).toQ ≤ (L1998Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1998Hwhi : ∀ i, ((L1998Hi i).toQ : ℝ) - ((L1998Cq i).toQ : ℝ) ≤ ((L1998Wq i).toQ : ℝ) := by
  intro i
  have h : (L1998Hi i).toQ - (L1998Cq i).toQ ≤ (L1998Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1998Ctx : NLCtx L1998Cert :=
  mkCtx L1998Cert L1998Hlo L1998Hhi L1998Hwlo L1998Hwhi

/-- **The packed terminal accepts `L1998`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1998Term : pCheckTerm L1998W L1998Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1998TermPos : ∀ x ∈ L1998Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1998Ctx) L1998W_le L1998W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1998Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1998Shape pshapes_len)
    L1998Shape hpos hfoldPS L1998Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1998Bank {x : Fin 6 → ℝ} (hx : x ∈ L1998Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1998TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1999 -/

def L1999Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1999Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1999Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1999Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1999Cert : NLICert6 := mkRad2Cert L1999Lo L1999Hi L1999Cq L1999Wq

def L1999W : Fin 6 → PInt := rad2W L1999Cert

theorem L1999W_le : ∀ i, (L1999Cert.wq i).toQ ≤ (L1999W i).toQ := rad2W_le _

theorem L1999W_nonneg : ∀ i, 0 ≤ (L1999Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1999Wq i).toQ := by fin_cases i <;> norm_num [L1999Wq, QR.toQ]
  exact h

theorem L1999Shape : L1999Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1999Hlo : ∀ i, ((L1999Lo i).toQ : ℝ) ≤ ((L1999Cq i).toQ : ℝ) := by
  intro i
  have h : (L1999Lo i).toQ ≤ (L1999Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1999Hhi : ∀ i, ((L1999Cq i).toQ : ℝ) ≤ ((L1999Hi i).toQ : ℝ) := by
  intro i
  have h : (L1999Cq i).toQ ≤ (L1999Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1999Hwlo : ∀ i, ((L1999Cq i).toQ : ℝ) - ((L1999Lo i).toQ : ℝ) ≤ ((L1999Wq i).toQ : ℝ) := by
  intro i
  have h : (L1999Cq i).toQ - (L1999Lo i).toQ ≤ (L1999Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1999Hwhi : ∀ i, ((L1999Hi i).toQ : ℝ) - ((L1999Cq i).toQ : ℝ) ≤ ((L1999Wq i).toQ : ℝ) := by
  intro i
  have h : (L1999Hi i).toQ - (L1999Cq i).toQ ≤ (L1999Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1999Ctx : NLCtx L1999Cert :=
  mkCtx L1999Cert L1999Hlo L1999Hhi L1999Hwlo L1999Hwhi

/-- **The packed terminal accepts `L1999`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1999Term : pCheckTerm L1999W L1999Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1999TermPos : ∀ x ∈ L1999Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1999Ctx) L1999W_le L1999W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1999Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1999Shape pshapes_len)
    L1999Shape hpos hfoldPS L1999Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1999Bank {x : Fin 6 → ℝ} (hx : x ∈ L1999Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1999TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
