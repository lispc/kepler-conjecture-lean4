/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_217 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3472 -/

def L3472Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3472Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3472Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3472Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3472Cert : NLICert6 := mkRad2Cert L3472Lo L3472Hi L3472Cq L3472Wq

def L3472W : Fin 6 → PInt := rad2W L3472Cert

theorem L3472W_le : ∀ i, (L3472Cert.wq i).toQ ≤ (L3472W i).toQ := rad2W_le _

theorem L3472W_nonneg : ∀ i, 0 ≤ (L3472Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3472Wq i).toQ := by fin_cases i <;> norm_num [L3472Wq, QR.toQ]
  exact h

theorem L3472Shape : L3472Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3472Hlo : ∀ i, ((L3472Lo i).toQ : ℝ) ≤ ((L3472Cq i).toQ : ℝ) := by
  intro i
  have h : (L3472Lo i).toQ ≤ (L3472Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3472Hhi : ∀ i, ((L3472Cq i).toQ : ℝ) ≤ ((L3472Hi i).toQ : ℝ) := by
  intro i
  have h : (L3472Cq i).toQ ≤ (L3472Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3472Hwlo : ∀ i, ((L3472Cq i).toQ : ℝ) - ((L3472Lo i).toQ : ℝ) ≤ ((L3472Wq i).toQ : ℝ) := by
  intro i
  have h : (L3472Cq i).toQ - (L3472Lo i).toQ ≤ (L3472Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3472Hwhi : ∀ i, ((L3472Hi i).toQ : ℝ) - ((L3472Cq i).toQ : ℝ) ≤ ((L3472Wq i).toQ : ℝ) := by
  intro i
  have h : (L3472Hi i).toQ - (L3472Cq i).toQ ≤ (L3472Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3472Ctx : NLCtx L3472Cert :=
  mkCtx L3472Cert L3472Hlo L3472Hhi L3472Hwlo L3472Hwhi

/-- **The packed terminal accepts `L3472`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3472Term : pCheckTerm L3472W L3472Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3472TermPos : ∀ x ∈ L3472Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3472Ctx) L3472W_le L3472W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3472Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3472Shape pshapes_len)
    L3472Shape hpos hfoldPS L3472Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3472Bank {x : Fin 6 → ℝ} (hx : x ∈ L3472Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3472TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3473 -/

def L3473Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3473Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3473Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(42897 : Int), 19999⟩]
def L3473Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3473Cert : NLICert6 := mkRad2Cert L3473Lo L3473Hi L3473Cq L3473Wq

def L3473W : Fin 6 → PInt := rad2W L3473Cert

theorem L3473W_le : ∀ i, (L3473Cert.wq i).toQ ≤ (L3473W i).toQ := rad2W_le _

theorem L3473W_nonneg : ∀ i, 0 ≤ (L3473Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3473Wq i).toQ := by fin_cases i <;> norm_num [L3473Wq, QR.toQ]
  exact h

theorem L3473Shape : L3473Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3473Hlo : ∀ i, ((L3473Lo i).toQ : ℝ) ≤ ((L3473Cq i).toQ : ℝ) := by
  intro i
  have h : (L3473Lo i).toQ ≤ (L3473Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3473Hhi : ∀ i, ((L3473Cq i).toQ : ℝ) ≤ ((L3473Hi i).toQ : ℝ) := by
  intro i
  have h : (L3473Cq i).toQ ≤ (L3473Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3473Hwlo : ∀ i, ((L3473Cq i).toQ : ℝ) - ((L3473Lo i).toQ : ℝ) ≤ ((L3473Wq i).toQ : ℝ) := by
  intro i
  have h : (L3473Cq i).toQ - (L3473Lo i).toQ ≤ (L3473Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3473Hwhi : ∀ i, ((L3473Hi i).toQ : ℝ) - ((L3473Cq i).toQ : ℝ) ≤ ((L3473Wq i).toQ : ℝ) := by
  intro i
  have h : (L3473Hi i).toQ - (L3473Cq i).toQ ≤ (L3473Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3473Ctx : NLCtx L3473Cert :=
  mkCtx L3473Cert L3473Hlo L3473Hhi L3473Hwlo L3473Hwhi

/-- **The packed terminal accepts `L3473`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3473Term : pCheckTerm L3473W L3473Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3473TermPos : ∀ x ∈ L3473Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3473Ctx) L3473W_le L3473W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3473Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3473Shape pshapes_len)
    L3473Shape hpos hfoldPS L3473Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3473Bank {x : Fin 6 → ℝ} (hx : x ∈ L3473Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3473TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3474 -/

def L3474Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3474Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3474Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3474Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3474Cert : NLICert6 := mkRad2Cert L3474Lo L3474Hi L3474Cq L3474Wq

def L3474W : Fin 6 → PInt := rad2W L3474Cert

theorem L3474W_le : ∀ i, (L3474Cert.wq i).toQ ≤ (L3474W i).toQ := rad2W_le _

theorem L3474W_nonneg : ∀ i, 0 ≤ (L3474Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3474Wq i).toQ := by fin_cases i <;> norm_num [L3474Wq, QR.toQ]
  exact h

theorem L3474Shape : L3474Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3474Hlo : ∀ i, ((L3474Lo i).toQ : ℝ) ≤ ((L3474Cq i).toQ : ℝ) := by
  intro i
  have h : (L3474Lo i).toQ ≤ (L3474Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3474Hhi : ∀ i, ((L3474Cq i).toQ : ℝ) ≤ ((L3474Hi i).toQ : ℝ) := by
  intro i
  have h : (L3474Cq i).toQ ≤ (L3474Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3474Hwlo : ∀ i, ((L3474Cq i).toQ : ℝ) - ((L3474Lo i).toQ : ℝ) ≤ ((L3474Wq i).toQ : ℝ) := by
  intro i
  have h : (L3474Cq i).toQ - (L3474Lo i).toQ ≤ (L3474Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3474Hwhi : ∀ i, ((L3474Hi i).toQ : ℝ) - ((L3474Cq i).toQ : ℝ) ≤ ((L3474Wq i).toQ : ℝ) := by
  intro i
  have h : (L3474Hi i).toQ - (L3474Cq i).toQ ≤ (L3474Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3474Ctx : NLCtx L3474Cert :=
  mkCtx L3474Cert L3474Hlo L3474Hhi L3474Hwlo L3474Hwhi

/-- **The packed terminal accepts `L3474`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3474Term : pCheckTerm L3474W L3474Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3474TermPos : ∀ x ∈ L3474Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3474Ctx) L3474W_le L3474W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3474Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3474Shape pshapes_len)
    L3474Shape hpos hfoldPS L3474Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3474Bank {x : Fin 6 → ℝ} (hx : x ∈ L3474Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3474TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3475 -/

def L3475Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3475Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3475Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3475Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3475Cert : NLICert6 := mkRad2Cert L3475Lo L3475Hi L3475Cq L3475Wq

def L3475W : Fin 6 → PInt := rad2W L3475Cert

theorem L3475W_le : ∀ i, (L3475Cert.wq i).toQ ≤ (L3475W i).toQ := rad2W_le _

theorem L3475W_nonneg : ∀ i, 0 ≤ (L3475Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3475Wq i).toQ := by fin_cases i <;> norm_num [L3475Wq, QR.toQ]
  exact h

theorem L3475Shape : L3475Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3475Hlo : ∀ i, ((L3475Lo i).toQ : ℝ) ≤ ((L3475Cq i).toQ : ℝ) := by
  intro i
  have h : (L3475Lo i).toQ ≤ (L3475Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3475Hhi : ∀ i, ((L3475Cq i).toQ : ℝ) ≤ ((L3475Hi i).toQ : ℝ) := by
  intro i
  have h : (L3475Cq i).toQ ≤ (L3475Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3475Hwlo : ∀ i, ((L3475Cq i).toQ : ℝ) - ((L3475Lo i).toQ : ℝ) ≤ ((L3475Wq i).toQ : ℝ) := by
  intro i
  have h : (L3475Cq i).toQ - (L3475Lo i).toQ ≤ (L3475Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3475Hwhi : ∀ i, ((L3475Hi i).toQ : ℝ) - ((L3475Cq i).toQ : ℝ) ≤ ((L3475Wq i).toQ : ℝ) := by
  intro i
  have h : (L3475Hi i).toQ - (L3475Cq i).toQ ≤ (L3475Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3475Ctx : NLCtx L3475Cert :=
  mkCtx L3475Cert L3475Hlo L3475Hhi L3475Hwlo L3475Hwhi

/-- **The packed terminal accepts `L3475`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3475Term : pCheckTerm L3475W L3475Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3475TermPos : ∀ x ∈ L3475Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3475Ctx) L3475W_le L3475W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3475Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3475Shape pshapes_len)
    L3475Shape hpos hfoldPS L3475Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3475Bank {x : Fin 6 → ℝ} (hx : x ∈ L3475Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3475TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3476 -/

def L3476Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3476Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3476Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3476Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3476Cert : NLICert6 := mkRad2Cert L3476Lo L3476Hi L3476Cq L3476Wq

def L3476W : Fin 6 → PInt := rad2W L3476Cert

theorem L3476W_le : ∀ i, (L3476Cert.wq i).toQ ≤ (L3476W i).toQ := rad2W_le _

theorem L3476W_nonneg : ∀ i, 0 ≤ (L3476Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3476Wq i).toQ := by fin_cases i <;> norm_num [L3476Wq, QR.toQ]
  exact h

theorem L3476Shape : L3476Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3476Hlo : ∀ i, ((L3476Lo i).toQ : ℝ) ≤ ((L3476Cq i).toQ : ℝ) := by
  intro i
  have h : (L3476Lo i).toQ ≤ (L3476Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3476Hhi : ∀ i, ((L3476Cq i).toQ : ℝ) ≤ ((L3476Hi i).toQ : ℝ) := by
  intro i
  have h : (L3476Cq i).toQ ≤ (L3476Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3476Hwlo : ∀ i, ((L3476Cq i).toQ : ℝ) - ((L3476Lo i).toQ : ℝ) ≤ ((L3476Wq i).toQ : ℝ) := by
  intro i
  have h : (L3476Cq i).toQ - (L3476Lo i).toQ ≤ (L3476Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3476Hwhi : ∀ i, ((L3476Hi i).toQ : ℝ) - ((L3476Cq i).toQ : ℝ) ≤ ((L3476Wq i).toQ : ℝ) := by
  intro i
  have h : (L3476Hi i).toQ - (L3476Cq i).toQ ≤ (L3476Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3476Ctx : NLCtx L3476Cert :=
  mkCtx L3476Cert L3476Hlo L3476Hhi L3476Hwlo L3476Hwhi

/-- **The packed terminal accepts `L3476`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3476Term : pCheckTerm L3476W L3476Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3476TermPos : ∀ x ∈ L3476Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3476Ctx) L3476W_le L3476W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3476Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3476Shape pshapes_len)
    L3476Shape hpos hfoldPS L3476Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3476Bank {x : Fin 6 → ℝ} (hx : x ∈ L3476Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3476TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3477 -/

def L3477Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3477Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3477Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3477Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3477Cert : NLICert6 := mkRad2Cert L3477Lo L3477Hi L3477Cq L3477Wq

def L3477W : Fin 6 → PInt := rad2W L3477Cert

theorem L3477W_le : ∀ i, (L3477Cert.wq i).toQ ≤ (L3477W i).toQ := rad2W_le _

theorem L3477W_nonneg : ∀ i, 0 ≤ (L3477Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3477Wq i).toQ := by fin_cases i <;> norm_num [L3477Wq, QR.toQ]
  exact h

theorem L3477Shape : L3477Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3477Hlo : ∀ i, ((L3477Lo i).toQ : ℝ) ≤ ((L3477Cq i).toQ : ℝ) := by
  intro i
  have h : (L3477Lo i).toQ ≤ (L3477Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3477Hhi : ∀ i, ((L3477Cq i).toQ : ℝ) ≤ ((L3477Hi i).toQ : ℝ) := by
  intro i
  have h : (L3477Cq i).toQ ≤ (L3477Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3477Hwlo : ∀ i, ((L3477Cq i).toQ : ℝ) - ((L3477Lo i).toQ : ℝ) ≤ ((L3477Wq i).toQ : ℝ) := by
  intro i
  have h : (L3477Cq i).toQ - (L3477Lo i).toQ ≤ (L3477Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3477Hwhi : ∀ i, ((L3477Hi i).toQ : ℝ) - ((L3477Cq i).toQ : ℝ) ≤ ((L3477Wq i).toQ : ℝ) := by
  intro i
  have h : (L3477Hi i).toQ - (L3477Cq i).toQ ≤ (L3477Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3477Ctx : NLCtx L3477Cert :=
  mkCtx L3477Cert L3477Hlo L3477Hhi L3477Hwlo L3477Hwhi

/-- **The packed terminal accepts `L3477`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3477Term : pCheckTerm L3477W L3477Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3477TermPos : ∀ x ∈ L3477Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3477Ctx) L3477W_le L3477W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3477Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3477Shape pshapes_len)
    L3477Shape hpos hfoldPS L3477Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3477Bank {x : Fin 6 → ℝ} (hx : x ∈ L3477Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3477TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3478 -/

def L3478Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3478Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3478Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3478Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3478Cert : NLICert6 := mkRad2Cert L3478Lo L3478Hi L3478Cq L3478Wq

def L3478W : Fin 6 → PInt := rad2W L3478Cert

theorem L3478W_le : ∀ i, (L3478Cert.wq i).toQ ≤ (L3478W i).toQ := rad2W_le _

theorem L3478W_nonneg : ∀ i, 0 ≤ (L3478Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3478Wq i).toQ := by fin_cases i <;> norm_num [L3478Wq, QR.toQ]
  exact h

theorem L3478Shape : L3478Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3478Hlo : ∀ i, ((L3478Lo i).toQ : ℝ) ≤ ((L3478Cq i).toQ : ℝ) := by
  intro i
  have h : (L3478Lo i).toQ ≤ (L3478Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3478Hhi : ∀ i, ((L3478Cq i).toQ : ℝ) ≤ ((L3478Hi i).toQ : ℝ) := by
  intro i
  have h : (L3478Cq i).toQ ≤ (L3478Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3478Hwlo : ∀ i, ((L3478Cq i).toQ : ℝ) - ((L3478Lo i).toQ : ℝ) ≤ ((L3478Wq i).toQ : ℝ) := by
  intro i
  have h : (L3478Cq i).toQ - (L3478Lo i).toQ ≤ (L3478Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3478Hwhi : ∀ i, ((L3478Hi i).toQ : ℝ) - ((L3478Cq i).toQ : ℝ) ≤ ((L3478Wq i).toQ : ℝ) := by
  intro i
  have h : (L3478Hi i).toQ - (L3478Cq i).toQ ≤ (L3478Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3478Ctx : NLCtx L3478Cert :=
  mkCtx L3478Cert L3478Hlo L3478Hhi L3478Hwlo L3478Hwhi

/-- **The packed terminal accepts `L3478`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3478Term : pCheckTerm L3478W L3478Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3478TermPos : ∀ x ∈ L3478Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3478Ctx) L3478W_le L3478W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3478Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3478Shape pshapes_len)
    L3478Shape hpos hfoldPS L3478Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3478Bank {x : Fin 6 → ℝ} (hx : x ∈ L3478Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3478TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3479 -/

def L3479Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3479Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3479Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3479Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3479Cert : NLICert6 := mkRad2Cert L3479Lo L3479Hi L3479Cq L3479Wq

def L3479W : Fin 6 → PInt := rad2W L3479Cert

theorem L3479W_le : ∀ i, (L3479Cert.wq i).toQ ≤ (L3479W i).toQ := rad2W_le _

theorem L3479W_nonneg : ∀ i, 0 ≤ (L3479Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3479Wq i).toQ := by fin_cases i <;> norm_num [L3479Wq, QR.toQ]
  exact h

theorem L3479Shape : L3479Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3479Hlo : ∀ i, ((L3479Lo i).toQ : ℝ) ≤ ((L3479Cq i).toQ : ℝ) := by
  intro i
  have h : (L3479Lo i).toQ ≤ (L3479Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3479Hhi : ∀ i, ((L3479Cq i).toQ : ℝ) ≤ ((L3479Hi i).toQ : ℝ) := by
  intro i
  have h : (L3479Cq i).toQ ≤ (L3479Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3479Hwlo : ∀ i, ((L3479Cq i).toQ : ℝ) - ((L3479Lo i).toQ : ℝ) ≤ ((L3479Wq i).toQ : ℝ) := by
  intro i
  have h : (L3479Cq i).toQ - (L3479Lo i).toQ ≤ (L3479Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3479Hwhi : ∀ i, ((L3479Hi i).toQ : ℝ) - ((L3479Cq i).toQ : ℝ) ≤ ((L3479Wq i).toQ : ℝ) := by
  intro i
  have h : (L3479Hi i).toQ - (L3479Cq i).toQ ≤ (L3479Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3479Ctx : NLCtx L3479Cert :=
  mkCtx L3479Cert L3479Hlo L3479Hhi L3479Hwlo L3479Hwhi

/-- **The packed terminal accepts `L3479`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3479Term : pCheckTerm L3479W L3479Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3479TermPos : ∀ x ∈ L3479Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3479Ctx) L3479W_le L3479W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3479Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3479Shape pshapes_len)
    L3479Shape hpos hfoldPS L3479Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3479Bank {x : Fin 6 → ℝ} (hx : x ∈ L3479Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3479TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3480 -/

def L3480Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3480Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3480Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3480Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3480Cert : NLICert6 := mkRad2Cert L3480Lo L3480Hi L3480Cq L3480Wq

def L3480W : Fin 6 → PInt := rad2W L3480Cert

theorem L3480W_le : ∀ i, (L3480Cert.wq i).toQ ≤ (L3480W i).toQ := rad2W_le _

theorem L3480W_nonneg : ∀ i, 0 ≤ (L3480Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3480Wq i).toQ := by fin_cases i <;> norm_num [L3480Wq, QR.toQ]
  exact h

theorem L3480Shape : L3480Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3480Hlo : ∀ i, ((L3480Lo i).toQ : ℝ) ≤ ((L3480Cq i).toQ : ℝ) := by
  intro i
  have h : (L3480Lo i).toQ ≤ (L3480Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3480Hhi : ∀ i, ((L3480Cq i).toQ : ℝ) ≤ ((L3480Hi i).toQ : ℝ) := by
  intro i
  have h : (L3480Cq i).toQ ≤ (L3480Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3480Hwlo : ∀ i, ((L3480Cq i).toQ : ℝ) - ((L3480Lo i).toQ : ℝ) ≤ ((L3480Wq i).toQ : ℝ) := by
  intro i
  have h : (L3480Cq i).toQ - (L3480Lo i).toQ ≤ (L3480Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3480Hwhi : ∀ i, ((L3480Hi i).toQ : ℝ) - ((L3480Cq i).toQ : ℝ) ≤ ((L3480Wq i).toQ : ℝ) := by
  intro i
  have h : (L3480Hi i).toQ - (L3480Cq i).toQ ≤ (L3480Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3480Ctx : NLCtx L3480Cert :=
  mkCtx L3480Cert L3480Hlo L3480Hhi L3480Hwlo L3480Hwhi

/-- **The packed terminal accepts `L3480`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3480Term : pCheckTerm L3480W L3480Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3480TermPos : ∀ x ∈ L3480Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3480Ctx) L3480W_le L3480W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3480Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3480Shape pshapes_len)
    L3480Shape hpos hfoldPS L3480Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3480Bank {x : Fin 6 → ℝ} (hx : x ∈ L3480Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3480TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3481 -/

def L3481Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3481Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3481Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3481Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3481Cert : NLICert6 := mkRad2Cert L3481Lo L3481Hi L3481Cq L3481Wq

def L3481W : Fin 6 → PInt := rad2W L3481Cert

theorem L3481W_le : ∀ i, (L3481Cert.wq i).toQ ≤ (L3481W i).toQ := rad2W_le _

theorem L3481W_nonneg : ∀ i, 0 ≤ (L3481Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3481Wq i).toQ := by fin_cases i <;> norm_num [L3481Wq, QR.toQ]
  exact h

theorem L3481Shape : L3481Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3481Hlo : ∀ i, ((L3481Lo i).toQ : ℝ) ≤ ((L3481Cq i).toQ : ℝ) := by
  intro i
  have h : (L3481Lo i).toQ ≤ (L3481Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3481Hhi : ∀ i, ((L3481Cq i).toQ : ℝ) ≤ ((L3481Hi i).toQ : ℝ) := by
  intro i
  have h : (L3481Cq i).toQ ≤ (L3481Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3481Hwlo : ∀ i, ((L3481Cq i).toQ : ℝ) - ((L3481Lo i).toQ : ℝ) ≤ ((L3481Wq i).toQ : ℝ) := by
  intro i
  have h : (L3481Cq i).toQ - (L3481Lo i).toQ ≤ (L3481Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3481Hwhi : ∀ i, ((L3481Hi i).toQ : ℝ) - ((L3481Cq i).toQ : ℝ) ≤ ((L3481Wq i).toQ : ℝ) := by
  intro i
  have h : (L3481Hi i).toQ - (L3481Cq i).toQ ≤ (L3481Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3481Ctx : NLCtx L3481Cert :=
  mkCtx L3481Cert L3481Hlo L3481Hhi L3481Hwlo L3481Hwhi

/-- **The packed terminal accepts `L3481`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3481Term : pCheckTerm L3481W L3481Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3481TermPos : ∀ x ∈ L3481Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3481Ctx) L3481W_le L3481W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3481Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3481Shape pshapes_len)
    L3481Shape hpos hfoldPS L3481Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3481Bank {x : Fin 6 → ℝ} (hx : x ∈ L3481Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3481TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3482 -/

def L3482Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3482Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3482Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3482Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3482Cert : NLICert6 := mkRad2Cert L3482Lo L3482Hi L3482Cq L3482Wq

def L3482W : Fin 6 → PInt := rad2W L3482Cert

theorem L3482W_le : ∀ i, (L3482Cert.wq i).toQ ≤ (L3482W i).toQ := rad2W_le _

theorem L3482W_nonneg : ∀ i, 0 ≤ (L3482Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3482Wq i).toQ := by fin_cases i <;> norm_num [L3482Wq, QR.toQ]
  exact h

theorem L3482Shape : L3482Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3482Hlo : ∀ i, ((L3482Lo i).toQ : ℝ) ≤ ((L3482Cq i).toQ : ℝ) := by
  intro i
  have h : (L3482Lo i).toQ ≤ (L3482Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3482Hhi : ∀ i, ((L3482Cq i).toQ : ℝ) ≤ ((L3482Hi i).toQ : ℝ) := by
  intro i
  have h : (L3482Cq i).toQ ≤ (L3482Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3482Hwlo : ∀ i, ((L3482Cq i).toQ : ℝ) - ((L3482Lo i).toQ : ℝ) ≤ ((L3482Wq i).toQ : ℝ) := by
  intro i
  have h : (L3482Cq i).toQ - (L3482Lo i).toQ ≤ (L3482Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3482Hwhi : ∀ i, ((L3482Hi i).toQ : ℝ) - ((L3482Cq i).toQ : ℝ) ≤ ((L3482Wq i).toQ : ℝ) := by
  intro i
  have h : (L3482Hi i).toQ - (L3482Cq i).toQ ≤ (L3482Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3482Ctx : NLCtx L3482Cert :=
  mkCtx L3482Cert L3482Hlo L3482Hhi L3482Hwlo L3482Hwhi

/-- **The packed terminal accepts `L3482`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3482Term : pCheckTerm L3482W L3482Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3482TermPos : ∀ x ∈ L3482Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3482Ctx) L3482W_le L3482W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3482Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3482Shape pshapes_len)
    L3482Shape hpos hfoldPS L3482Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3482Bank {x : Fin 6 → ℝ} (hx : x ∈ L3482Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3482TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3483 -/

def L3483Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3483Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3483Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3483Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3483Cert : NLICert6 := mkRad2Cert L3483Lo L3483Hi L3483Cq L3483Wq

def L3483W : Fin 6 → PInt := rad2W L3483Cert

theorem L3483W_le : ∀ i, (L3483Cert.wq i).toQ ≤ (L3483W i).toQ := rad2W_le _

theorem L3483W_nonneg : ∀ i, 0 ≤ (L3483Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3483Wq i).toQ := by fin_cases i <;> norm_num [L3483Wq, QR.toQ]
  exact h

theorem L3483Shape : L3483Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3483Hlo : ∀ i, ((L3483Lo i).toQ : ℝ) ≤ ((L3483Cq i).toQ : ℝ) := by
  intro i
  have h : (L3483Lo i).toQ ≤ (L3483Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3483Hhi : ∀ i, ((L3483Cq i).toQ : ℝ) ≤ ((L3483Hi i).toQ : ℝ) := by
  intro i
  have h : (L3483Cq i).toQ ≤ (L3483Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3483Hwlo : ∀ i, ((L3483Cq i).toQ : ℝ) - ((L3483Lo i).toQ : ℝ) ≤ ((L3483Wq i).toQ : ℝ) := by
  intro i
  have h : (L3483Cq i).toQ - (L3483Lo i).toQ ≤ (L3483Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3483Hwhi : ∀ i, ((L3483Hi i).toQ : ℝ) - ((L3483Cq i).toQ : ℝ) ≤ ((L3483Wq i).toQ : ℝ) := by
  intro i
  have h : (L3483Hi i).toQ - (L3483Cq i).toQ ≤ (L3483Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3483Ctx : NLCtx L3483Cert :=
  mkCtx L3483Cert L3483Hlo L3483Hhi L3483Hwlo L3483Hwhi

/-- **The packed terminal accepts `L3483`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3483Term : pCheckTerm L3483W L3483Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3483TermPos : ∀ x ∈ L3483Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3483Ctx) L3483W_le L3483W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3483Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3483Shape pshapes_len)
    L3483Shape hpos hfoldPS L3483Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3483Bank {x : Fin 6 → ℝ} (hx : x ∈ L3483Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3483TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3484 -/

def L3484Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3484Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3484Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3484Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3484Cert : NLICert6 := mkRad2Cert L3484Lo L3484Hi L3484Cq L3484Wq

def L3484W : Fin 6 → PInt := rad2W L3484Cert

theorem L3484W_le : ∀ i, (L3484Cert.wq i).toQ ≤ (L3484W i).toQ := rad2W_le _

theorem L3484W_nonneg : ∀ i, 0 ≤ (L3484Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3484Wq i).toQ := by fin_cases i <;> norm_num [L3484Wq, QR.toQ]
  exact h

theorem L3484Shape : L3484Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3484Hlo : ∀ i, ((L3484Lo i).toQ : ℝ) ≤ ((L3484Cq i).toQ : ℝ) := by
  intro i
  have h : (L3484Lo i).toQ ≤ (L3484Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3484Hhi : ∀ i, ((L3484Cq i).toQ : ℝ) ≤ ((L3484Hi i).toQ : ℝ) := by
  intro i
  have h : (L3484Cq i).toQ ≤ (L3484Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3484Hwlo : ∀ i, ((L3484Cq i).toQ : ℝ) - ((L3484Lo i).toQ : ℝ) ≤ ((L3484Wq i).toQ : ℝ) := by
  intro i
  have h : (L3484Cq i).toQ - (L3484Lo i).toQ ≤ (L3484Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3484Hwhi : ∀ i, ((L3484Hi i).toQ : ℝ) - ((L3484Cq i).toQ : ℝ) ≤ ((L3484Wq i).toQ : ℝ) := by
  intro i
  have h : (L3484Hi i).toQ - (L3484Cq i).toQ ≤ (L3484Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3484Ctx : NLCtx L3484Cert :=
  mkCtx L3484Cert L3484Hlo L3484Hhi L3484Hwlo L3484Hwhi

/-- **The packed terminal accepts `L3484`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3484Term : pCheckTerm L3484W L3484Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3484TermPos : ∀ x ∈ L3484Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3484Ctx) L3484W_le L3484W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3484Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3484Shape pshapes_len)
    L3484Shape hpos hfoldPS L3484Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3484Bank {x : Fin 6 → ℝ} (hx : x ∈ L3484Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3484TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3485 -/

def L3485Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3485Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3485Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3485Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3485Cert : NLICert6 := mkRad2Cert L3485Lo L3485Hi L3485Cq L3485Wq

def L3485W : Fin 6 → PInt := rad2W L3485Cert

theorem L3485W_le : ∀ i, (L3485Cert.wq i).toQ ≤ (L3485W i).toQ := rad2W_le _

theorem L3485W_nonneg : ∀ i, 0 ≤ (L3485Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3485Wq i).toQ := by fin_cases i <;> norm_num [L3485Wq, QR.toQ]
  exact h

theorem L3485Shape : L3485Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3485Hlo : ∀ i, ((L3485Lo i).toQ : ℝ) ≤ ((L3485Cq i).toQ : ℝ) := by
  intro i
  have h : (L3485Lo i).toQ ≤ (L3485Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3485Hhi : ∀ i, ((L3485Cq i).toQ : ℝ) ≤ ((L3485Hi i).toQ : ℝ) := by
  intro i
  have h : (L3485Cq i).toQ ≤ (L3485Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3485Hwlo : ∀ i, ((L3485Cq i).toQ : ℝ) - ((L3485Lo i).toQ : ℝ) ≤ ((L3485Wq i).toQ : ℝ) := by
  intro i
  have h : (L3485Cq i).toQ - (L3485Lo i).toQ ≤ (L3485Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3485Hwhi : ∀ i, ((L3485Hi i).toQ : ℝ) - ((L3485Cq i).toQ : ℝ) ≤ ((L3485Wq i).toQ : ℝ) := by
  intro i
  have h : (L3485Hi i).toQ - (L3485Cq i).toQ ≤ (L3485Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3485Ctx : NLCtx L3485Cert :=
  mkCtx L3485Cert L3485Hlo L3485Hhi L3485Hwlo L3485Hwhi

/-- **The packed terminal accepts `L3485`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3485Term : pCheckTerm L3485W L3485Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3485TermPos : ∀ x ∈ L3485Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3485Ctx) L3485W_le L3485W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3485Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3485Shape pshapes_len)
    L3485Shape hpos hfoldPS L3485Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3485Bank {x : Fin 6 → ℝ} (hx : x ∈ L3485Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3485TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3486 -/

def L3486Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3486Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3486Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3486Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3486Cert : NLICert6 := mkRad2Cert L3486Lo L3486Hi L3486Cq L3486Wq

def L3486W : Fin 6 → PInt := rad2W L3486Cert

theorem L3486W_le : ∀ i, (L3486Cert.wq i).toQ ≤ (L3486W i).toQ := rad2W_le _

theorem L3486W_nonneg : ∀ i, 0 ≤ (L3486Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3486Wq i).toQ := by fin_cases i <;> norm_num [L3486Wq, QR.toQ]
  exact h

theorem L3486Shape : L3486Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3486Hlo : ∀ i, ((L3486Lo i).toQ : ℝ) ≤ ((L3486Cq i).toQ : ℝ) := by
  intro i
  have h : (L3486Lo i).toQ ≤ (L3486Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3486Hhi : ∀ i, ((L3486Cq i).toQ : ℝ) ≤ ((L3486Hi i).toQ : ℝ) := by
  intro i
  have h : (L3486Cq i).toQ ≤ (L3486Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3486Hwlo : ∀ i, ((L3486Cq i).toQ : ℝ) - ((L3486Lo i).toQ : ℝ) ≤ ((L3486Wq i).toQ : ℝ) := by
  intro i
  have h : (L3486Cq i).toQ - (L3486Lo i).toQ ≤ (L3486Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3486Hwhi : ∀ i, ((L3486Hi i).toQ : ℝ) - ((L3486Cq i).toQ : ℝ) ≤ ((L3486Wq i).toQ : ℝ) := by
  intro i
  have h : (L3486Hi i).toQ - (L3486Cq i).toQ ≤ (L3486Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3486Ctx : NLCtx L3486Cert :=
  mkCtx L3486Cert L3486Hlo L3486Hhi L3486Hwlo L3486Hwhi

/-- **The packed terminal accepts `L3486`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3486Term : pCheckTerm L3486W L3486Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3486TermPos : ∀ x ∈ L3486Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3486Ctx) L3486W_le L3486W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3486Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3486Shape pshapes_len)
    L3486Shape hpos hfoldPS L3486Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3486Bank {x : Fin 6 → ℝ} (hx : x ∈ L3486Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3486TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3487 -/

def L3487Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3487Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3487Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3487Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3487Cert : NLICert6 := mkRad2Cert L3487Lo L3487Hi L3487Cq L3487Wq

def L3487W : Fin 6 → PInt := rad2W L3487Cert

theorem L3487W_le : ∀ i, (L3487Cert.wq i).toQ ≤ (L3487W i).toQ := rad2W_le _

theorem L3487W_nonneg : ∀ i, 0 ≤ (L3487Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3487Wq i).toQ := by fin_cases i <;> norm_num [L3487Wq, QR.toQ]
  exact h

theorem L3487Shape : L3487Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3487Hlo : ∀ i, ((L3487Lo i).toQ : ℝ) ≤ ((L3487Cq i).toQ : ℝ) := by
  intro i
  have h : (L3487Lo i).toQ ≤ (L3487Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3487Hhi : ∀ i, ((L3487Cq i).toQ : ℝ) ≤ ((L3487Hi i).toQ : ℝ) := by
  intro i
  have h : (L3487Cq i).toQ ≤ (L3487Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3487Hwlo : ∀ i, ((L3487Cq i).toQ : ℝ) - ((L3487Lo i).toQ : ℝ) ≤ ((L3487Wq i).toQ : ℝ) := by
  intro i
  have h : (L3487Cq i).toQ - (L3487Lo i).toQ ≤ (L3487Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3487Hwhi : ∀ i, ((L3487Hi i).toQ : ℝ) - ((L3487Cq i).toQ : ℝ) ≤ ((L3487Wq i).toQ : ℝ) := by
  intro i
  have h : (L3487Hi i).toQ - (L3487Cq i).toQ ≤ (L3487Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3487Ctx : NLCtx L3487Cert :=
  mkCtx L3487Cert L3487Hlo L3487Hhi L3487Hwlo L3487Hwhi

/-- **The packed terminal accepts `L3487`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3487Term : pCheckTerm L3487W L3487Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3487TermPos : ∀ x ∈ L3487Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3487Ctx) L3487W_le L3487W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3487Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3487Shape pshapes_len)
    L3487Shape hpos hfoldPS L3487Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3487Bank {x : Fin 6 → ℝ} (hx : x ∈ L3487Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3487TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
