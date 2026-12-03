/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_092 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1472 -/

def L1472Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1472Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1472Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1472Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1472Cert : NLICert6 := mkRad2Cert L1472Lo L1472Hi L1472Cq L1472Wq

def L1472W : Fin 6 → PInt := rad2W L1472Cert

theorem L1472W_le : ∀ i, (L1472Cert.wq i).toQ ≤ (L1472W i).toQ := rad2W_le _

theorem L1472W_nonneg : ∀ i, 0 ≤ (L1472Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1472Wq i).toQ := by fin_cases i <;> norm_num [L1472Wq, QR.toQ]
  exact h

theorem L1472Shape : L1472Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1472Hlo : ∀ i, ((L1472Lo i).toQ : ℝ) ≤ ((L1472Cq i).toQ : ℝ) := by
  intro i
  have h : (L1472Lo i).toQ ≤ (L1472Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1472Hhi : ∀ i, ((L1472Cq i).toQ : ℝ) ≤ ((L1472Hi i).toQ : ℝ) := by
  intro i
  have h : (L1472Cq i).toQ ≤ (L1472Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1472Hwlo : ∀ i, ((L1472Cq i).toQ : ℝ) - ((L1472Lo i).toQ : ℝ) ≤ ((L1472Wq i).toQ : ℝ) := by
  intro i
  have h : (L1472Cq i).toQ - (L1472Lo i).toQ ≤ (L1472Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1472Hwhi : ∀ i, ((L1472Hi i).toQ : ℝ) - ((L1472Cq i).toQ : ℝ) ≤ ((L1472Wq i).toQ : ℝ) := by
  intro i
  have h : (L1472Hi i).toQ - (L1472Cq i).toQ ≤ (L1472Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1472Ctx : NLCtx L1472Cert :=
  mkCtx L1472Cert L1472Hlo L1472Hhi L1472Hwlo L1472Hwhi

/-- **The packed terminal accepts `L1472`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1472Term : pCheckTerm L1472W L1472Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1472TermPos : ∀ x ∈ L1472Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1472Ctx) L1472W_le L1472W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1472Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1472Shape pshapes_len)
    L1472Shape hpos hfoldPS L1472Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1472Bank {x : Fin 6 → ℝ} (hx : x ∈ L1472Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1472TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1473 -/

def L1473Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1473Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1473Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1473Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1473Cert : NLICert6 := mkRad2Cert L1473Lo L1473Hi L1473Cq L1473Wq

def L1473W : Fin 6 → PInt := rad2W L1473Cert

theorem L1473W_le : ∀ i, (L1473Cert.wq i).toQ ≤ (L1473W i).toQ := rad2W_le _

theorem L1473W_nonneg : ∀ i, 0 ≤ (L1473Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1473Wq i).toQ := by fin_cases i <;> norm_num [L1473Wq, QR.toQ]
  exact h

theorem L1473Shape : L1473Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1473Hlo : ∀ i, ((L1473Lo i).toQ : ℝ) ≤ ((L1473Cq i).toQ : ℝ) := by
  intro i
  have h : (L1473Lo i).toQ ≤ (L1473Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1473Hhi : ∀ i, ((L1473Cq i).toQ : ℝ) ≤ ((L1473Hi i).toQ : ℝ) := by
  intro i
  have h : (L1473Cq i).toQ ≤ (L1473Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1473Hwlo : ∀ i, ((L1473Cq i).toQ : ℝ) - ((L1473Lo i).toQ : ℝ) ≤ ((L1473Wq i).toQ : ℝ) := by
  intro i
  have h : (L1473Cq i).toQ - (L1473Lo i).toQ ≤ (L1473Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1473Hwhi : ∀ i, ((L1473Hi i).toQ : ℝ) - ((L1473Cq i).toQ : ℝ) ≤ ((L1473Wq i).toQ : ℝ) := by
  intro i
  have h : (L1473Hi i).toQ - (L1473Cq i).toQ ≤ (L1473Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1473Ctx : NLCtx L1473Cert :=
  mkCtx L1473Cert L1473Hlo L1473Hhi L1473Hwlo L1473Hwhi

/-- **The packed terminal accepts `L1473`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1473Term : pCheckTerm L1473W L1473Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1473TermPos : ∀ x ∈ L1473Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1473Ctx) L1473W_le L1473W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1473Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1473Shape pshapes_len)
    L1473Shape hpos hfoldPS L1473Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1473Bank {x : Fin 6 → ℝ} (hx : x ∈ L1473Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1473TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1474 -/

def L1474Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1474Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1474Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1474Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1474Cert : NLICert6 := mkRad2Cert L1474Lo L1474Hi L1474Cq L1474Wq

def L1474W : Fin 6 → PInt := rad2W L1474Cert

theorem L1474W_le : ∀ i, (L1474Cert.wq i).toQ ≤ (L1474W i).toQ := rad2W_le _

theorem L1474W_nonneg : ∀ i, 0 ≤ (L1474Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1474Wq i).toQ := by fin_cases i <;> norm_num [L1474Wq, QR.toQ]
  exact h

theorem L1474Shape : L1474Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1474Hlo : ∀ i, ((L1474Lo i).toQ : ℝ) ≤ ((L1474Cq i).toQ : ℝ) := by
  intro i
  have h : (L1474Lo i).toQ ≤ (L1474Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1474Hhi : ∀ i, ((L1474Cq i).toQ : ℝ) ≤ ((L1474Hi i).toQ : ℝ) := by
  intro i
  have h : (L1474Cq i).toQ ≤ (L1474Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1474Hwlo : ∀ i, ((L1474Cq i).toQ : ℝ) - ((L1474Lo i).toQ : ℝ) ≤ ((L1474Wq i).toQ : ℝ) := by
  intro i
  have h : (L1474Cq i).toQ - (L1474Lo i).toQ ≤ (L1474Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1474Hwhi : ∀ i, ((L1474Hi i).toQ : ℝ) - ((L1474Cq i).toQ : ℝ) ≤ ((L1474Wq i).toQ : ℝ) := by
  intro i
  have h : (L1474Hi i).toQ - (L1474Cq i).toQ ≤ (L1474Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1474Ctx : NLCtx L1474Cert :=
  mkCtx L1474Cert L1474Hlo L1474Hhi L1474Hwlo L1474Hwhi

/-- **The packed terminal accepts `L1474`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1474Term : pCheckTerm L1474W L1474Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1474TermPos : ∀ x ∈ L1474Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1474Ctx) L1474W_le L1474W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1474Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1474Shape pshapes_len)
    L1474Shape hpos hfoldPS L1474Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1474Bank {x : Fin 6 → ℝ} (hx : x ∈ L1474Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1474TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1475 -/

def L1475Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1475Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1475Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1475Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1475Cert : NLICert6 := mkRad2Cert L1475Lo L1475Hi L1475Cq L1475Wq

def L1475W : Fin 6 → PInt := rad2W L1475Cert

theorem L1475W_le : ∀ i, (L1475Cert.wq i).toQ ≤ (L1475W i).toQ := rad2W_le _

theorem L1475W_nonneg : ∀ i, 0 ≤ (L1475Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1475Wq i).toQ := by fin_cases i <;> norm_num [L1475Wq, QR.toQ]
  exact h

theorem L1475Shape : L1475Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1475Hlo : ∀ i, ((L1475Lo i).toQ : ℝ) ≤ ((L1475Cq i).toQ : ℝ) := by
  intro i
  have h : (L1475Lo i).toQ ≤ (L1475Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1475Hhi : ∀ i, ((L1475Cq i).toQ : ℝ) ≤ ((L1475Hi i).toQ : ℝ) := by
  intro i
  have h : (L1475Cq i).toQ ≤ (L1475Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1475Hwlo : ∀ i, ((L1475Cq i).toQ : ℝ) - ((L1475Lo i).toQ : ℝ) ≤ ((L1475Wq i).toQ : ℝ) := by
  intro i
  have h : (L1475Cq i).toQ - (L1475Lo i).toQ ≤ (L1475Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1475Hwhi : ∀ i, ((L1475Hi i).toQ : ℝ) - ((L1475Cq i).toQ : ℝ) ≤ ((L1475Wq i).toQ : ℝ) := by
  intro i
  have h : (L1475Hi i).toQ - (L1475Cq i).toQ ≤ (L1475Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1475Ctx : NLCtx L1475Cert :=
  mkCtx L1475Cert L1475Hlo L1475Hhi L1475Hwlo L1475Hwhi

/-- **The packed terminal accepts `L1475`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1475Term : pCheckTerm L1475W L1475Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1475TermPos : ∀ x ∈ L1475Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1475Ctx) L1475W_le L1475W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1475Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1475Shape pshapes_len)
    L1475Shape hpos hfoldPS L1475Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1475Bank {x : Fin 6 → ℝ} (hx : x ∈ L1475Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1475TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1476 -/

def L1476Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1476Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1476Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1476Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1476Cert : NLICert6 := mkRad2Cert L1476Lo L1476Hi L1476Cq L1476Wq

def L1476W : Fin 6 → PInt := rad2W L1476Cert

theorem L1476W_le : ∀ i, (L1476Cert.wq i).toQ ≤ (L1476W i).toQ := rad2W_le _

theorem L1476W_nonneg : ∀ i, 0 ≤ (L1476Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1476Wq i).toQ := by fin_cases i <;> norm_num [L1476Wq, QR.toQ]
  exact h

theorem L1476Shape : L1476Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1476Hlo : ∀ i, ((L1476Lo i).toQ : ℝ) ≤ ((L1476Cq i).toQ : ℝ) := by
  intro i
  have h : (L1476Lo i).toQ ≤ (L1476Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1476Hhi : ∀ i, ((L1476Cq i).toQ : ℝ) ≤ ((L1476Hi i).toQ : ℝ) := by
  intro i
  have h : (L1476Cq i).toQ ≤ (L1476Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1476Hwlo : ∀ i, ((L1476Cq i).toQ : ℝ) - ((L1476Lo i).toQ : ℝ) ≤ ((L1476Wq i).toQ : ℝ) := by
  intro i
  have h : (L1476Cq i).toQ - (L1476Lo i).toQ ≤ (L1476Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1476Hwhi : ∀ i, ((L1476Hi i).toQ : ℝ) - ((L1476Cq i).toQ : ℝ) ≤ ((L1476Wq i).toQ : ℝ) := by
  intro i
  have h : (L1476Hi i).toQ - (L1476Cq i).toQ ≤ (L1476Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1476Ctx : NLCtx L1476Cert :=
  mkCtx L1476Cert L1476Hlo L1476Hhi L1476Hwlo L1476Hwhi

/-- **The packed terminal accepts `L1476`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1476Term : pCheckTerm L1476W L1476Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1476TermPos : ∀ x ∈ L1476Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1476Ctx) L1476W_le L1476W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1476Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1476Shape pshapes_len)
    L1476Shape hpos hfoldPS L1476Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1476Bank {x : Fin 6 → ℝ} (hx : x ∈ L1476Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1476TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1477 -/

def L1477Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1477Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1477Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1477Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1477Cert : NLICert6 := mkRad2Cert L1477Lo L1477Hi L1477Cq L1477Wq

def L1477W : Fin 6 → PInt := rad2W L1477Cert

theorem L1477W_le : ∀ i, (L1477Cert.wq i).toQ ≤ (L1477W i).toQ := rad2W_le _

theorem L1477W_nonneg : ∀ i, 0 ≤ (L1477Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1477Wq i).toQ := by fin_cases i <;> norm_num [L1477Wq, QR.toQ]
  exact h

theorem L1477Shape : L1477Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1477Hlo : ∀ i, ((L1477Lo i).toQ : ℝ) ≤ ((L1477Cq i).toQ : ℝ) := by
  intro i
  have h : (L1477Lo i).toQ ≤ (L1477Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1477Hhi : ∀ i, ((L1477Cq i).toQ : ℝ) ≤ ((L1477Hi i).toQ : ℝ) := by
  intro i
  have h : (L1477Cq i).toQ ≤ (L1477Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1477Hwlo : ∀ i, ((L1477Cq i).toQ : ℝ) - ((L1477Lo i).toQ : ℝ) ≤ ((L1477Wq i).toQ : ℝ) := by
  intro i
  have h : (L1477Cq i).toQ - (L1477Lo i).toQ ≤ (L1477Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1477Hwhi : ∀ i, ((L1477Hi i).toQ : ℝ) - ((L1477Cq i).toQ : ℝ) ≤ ((L1477Wq i).toQ : ℝ) := by
  intro i
  have h : (L1477Hi i).toQ - (L1477Cq i).toQ ≤ (L1477Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1477Ctx : NLCtx L1477Cert :=
  mkCtx L1477Cert L1477Hlo L1477Hhi L1477Hwlo L1477Hwhi

/-- **The packed terminal accepts `L1477`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1477Term : pCheckTerm L1477W L1477Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1477TermPos : ∀ x ∈ L1477Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1477Ctx) L1477W_le L1477W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1477Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1477Shape pshapes_len)
    L1477Shape hpos hfoldPS L1477Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1477Bank {x : Fin 6 → ℝ} (hx : x ∈ L1477Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1477TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1478 -/

def L1478Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1478Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1478Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1478Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1478Cert : NLICert6 := mkRad2Cert L1478Lo L1478Hi L1478Cq L1478Wq

def L1478W : Fin 6 → PInt := rad2W L1478Cert

theorem L1478W_le : ∀ i, (L1478Cert.wq i).toQ ≤ (L1478W i).toQ := rad2W_le _

theorem L1478W_nonneg : ∀ i, 0 ≤ (L1478Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1478Wq i).toQ := by fin_cases i <;> norm_num [L1478Wq, QR.toQ]
  exact h

theorem L1478Shape : L1478Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1478Hlo : ∀ i, ((L1478Lo i).toQ : ℝ) ≤ ((L1478Cq i).toQ : ℝ) := by
  intro i
  have h : (L1478Lo i).toQ ≤ (L1478Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1478Hhi : ∀ i, ((L1478Cq i).toQ : ℝ) ≤ ((L1478Hi i).toQ : ℝ) := by
  intro i
  have h : (L1478Cq i).toQ ≤ (L1478Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1478Hwlo : ∀ i, ((L1478Cq i).toQ : ℝ) - ((L1478Lo i).toQ : ℝ) ≤ ((L1478Wq i).toQ : ℝ) := by
  intro i
  have h : (L1478Cq i).toQ - (L1478Lo i).toQ ≤ (L1478Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1478Hwhi : ∀ i, ((L1478Hi i).toQ : ℝ) - ((L1478Cq i).toQ : ℝ) ≤ ((L1478Wq i).toQ : ℝ) := by
  intro i
  have h : (L1478Hi i).toQ - (L1478Cq i).toQ ≤ (L1478Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1478Ctx : NLCtx L1478Cert :=
  mkCtx L1478Cert L1478Hlo L1478Hhi L1478Hwlo L1478Hwhi

/-- **The packed terminal accepts `L1478`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1478Term : pCheckTerm L1478W L1478Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1478TermPos : ∀ x ∈ L1478Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1478Ctx) L1478W_le L1478W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1478Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1478Shape pshapes_len)
    L1478Shape hpos hfoldPS L1478Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1478Bank {x : Fin 6 → ℝ} (hx : x ∈ L1478Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1478TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1479 -/

def L1479Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1479Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1479Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1479Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1479Cert : NLICert6 := mkRad2Cert L1479Lo L1479Hi L1479Cq L1479Wq

def L1479W : Fin 6 → PInt := rad2W L1479Cert

theorem L1479W_le : ∀ i, (L1479Cert.wq i).toQ ≤ (L1479W i).toQ := rad2W_le _

theorem L1479W_nonneg : ∀ i, 0 ≤ (L1479Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1479Wq i).toQ := by fin_cases i <;> norm_num [L1479Wq, QR.toQ]
  exact h

theorem L1479Shape : L1479Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1479Hlo : ∀ i, ((L1479Lo i).toQ : ℝ) ≤ ((L1479Cq i).toQ : ℝ) := by
  intro i
  have h : (L1479Lo i).toQ ≤ (L1479Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1479Hhi : ∀ i, ((L1479Cq i).toQ : ℝ) ≤ ((L1479Hi i).toQ : ℝ) := by
  intro i
  have h : (L1479Cq i).toQ ≤ (L1479Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1479Hwlo : ∀ i, ((L1479Cq i).toQ : ℝ) - ((L1479Lo i).toQ : ℝ) ≤ ((L1479Wq i).toQ : ℝ) := by
  intro i
  have h : (L1479Cq i).toQ - (L1479Lo i).toQ ≤ (L1479Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1479Hwhi : ∀ i, ((L1479Hi i).toQ : ℝ) - ((L1479Cq i).toQ : ℝ) ≤ ((L1479Wq i).toQ : ℝ) := by
  intro i
  have h : (L1479Hi i).toQ - (L1479Cq i).toQ ≤ (L1479Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1479Ctx : NLCtx L1479Cert :=
  mkCtx L1479Cert L1479Hlo L1479Hhi L1479Hwlo L1479Hwhi

/-- **The packed terminal accepts `L1479`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1479Term : pCheckTerm L1479W L1479Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1479TermPos : ∀ x ∈ L1479Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1479Ctx) L1479W_le L1479W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1479Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1479Shape pshapes_len)
    L1479Shape hpos hfoldPS L1479Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1479Bank {x : Fin 6 → ℝ} (hx : x ∈ L1479Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1479TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1480 -/

def L1480Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1480Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1480Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1480Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1480Cert : NLICert6 := mkRad2Cert L1480Lo L1480Hi L1480Cq L1480Wq

def L1480W : Fin 6 → PInt := rad2W L1480Cert

theorem L1480W_le : ∀ i, (L1480Cert.wq i).toQ ≤ (L1480W i).toQ := rad2W_le _

theorem L1480W_nonneg : ∀ i, 0 ≤ (L1480Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1480Wq i).toQ := by fin_cases i <;> norm_num [L1480Wq, QR.toQ]
  exact h

theorem L1480Shape : L1480Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1480Hlo : ∀ i, ((L1480Lo i).toQ : ℝ) ≤ ((L1480Cq i).toQ : ℝ) := by
  intro i
  have h : (L1480Lo i).toQ ≤ (L1480Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1480Hhi : ∀ i, ((L1480Cq i).toQ : ℝ) ≤ ((L1480Hi i).toQ : ℝ) := by
  intro i
  have h : (L1480Cq i).toQ ≤ (L1480Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1480Hwlo : ∀ i, ((L1480Cq i).toQ : ℝ) - ((L1480Lo i).toQ : ℝ) ≤ ((L1480Wq i).toQ : ℝ) := by
  intro i
  have h : (L1480Cq i).toQ - (L1480Lo i).toQ ≤ (L1480Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1480Hwhi : ∀ i, ((L1480Hi i).toQ : ℝ) - ((L1480Cq i).toQ : ℝ) ≤ ((L1480Wq i).toQ : ℝ) := by
  intro i
  have h : (L1480Hi i).toQ - (L1480Cq i).toQ ≤ (L1480Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1480Ctx : NLCtx L1480Cert :=
  mkCtx L1480Cert L1480Hlo L1480Hhi L1480Hwlo L1480Hwhi

/-- **The packed terminal accepts `L1480`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1480Term : pCheckTerm L1480W L1480Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1480TermPos : ∀ x ∈ L1480Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1480Ctx) L1480W_le L1480W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1480Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1480Shape pshapes_len)
    L1480Shape hpos hfoldPS L1480Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1480Bank {x : Fin 6 → ℝ} (hx : x ∈ L1480Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1480TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1481 -/

def L1481Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1481Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1481Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1481Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1481Cert : NLICert6 := mkRad2Cert L1481Lo L1481Hi L1481Cq L1481Wq

def L1481W : Fin 6 → PInt := rad2W L1481Cert

theorem L1481W_le : ∀ i, (L1481Cert.wq i).toQ ≤ (L1481W i).toQ := rad2W_le _

theorem L1481W_nonneg : ∀ i, 0 ≤ (L1481Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1481Wq i).toQ := by fin_cases i <;> norm_num [L1481Wq, QR.toQ]
  exact h

theorem L1481Shape : L1481Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1481Hlo : ∀ i, ((L1481Lo i).toQ : ℝ) ≤ ((L1481Cq i).toQ : ℝ) := by
  intro i
  have h : (L1481Lo i).toQ ≤ (L1481Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1481Hhi : ∀ i, ((L1481Cq i).toQ : ℝ) ≤ ((L1481Hi i).toQ : ℝ) := by
  intro i
  have h : (L1481Cq i).toQ ≤ (L1481Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1481Hwlo : ∀ i, ((L1481Cq i).toQ : ℝ) - ((L1481Lo i).toQ : ℝ) ≤ ((L1481Wq i).toQ : ℝ) := by
  intro i
  have h : (L1481Cq i).toQ - (L1481Lo i).toQ ≤ (L1481Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1481Hwhi : ∀ i, ((L1481Hi i).toQ : ℝ) - ((L1481Cq i).toQ : ℝ) ≤ ((L1481Wq i).toQ : ℝ) := by
  intro i
  have h : (L1481Hi i).toQ - (L1481Cq i).toQ ≤ (L1481Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1481Ctx : NLCtx L1481Cert :=
  mkCtx L1481Cert L1481Hlo L1481Hhi L1481Hwlo L1481Hwhi

/-- **The packed terminal accepts `L1481`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1481Term : pCheckTerm L1481W L1481Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1481TermPos : ∀ x ∈ L1481Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1481Ctx) L1481W_le L1481W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1481Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1481Shape pshapes_len)
    L1481Shape hpos hfoldPS L1481Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1481Bank {x : Fin 6 → ℝ} (hx : x ∈ L1481Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1481TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1482 -/

def L1482Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1482Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1482Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1482Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1482Cert : NLICert6 := mkRad2Cert L1482Lo L1482Hi L1482Cq L1482Wq

def L1482W : Fin 6 → PInt := rad2W L1482Cert

theorem L1482W_le : ∀ i, (L1482Cert.wq i).toQ ≤ (L1482W i).toQ := rad2W_le _

theorem L1482W_nonneg : ∀ i, 0 ≤ (L1482Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1482Wq i).toQ := by fin_cases i <;> norm_num [L1482Wq, QR.toQ]
  exact h

theorem L1482Shape : L1482Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1482Hlo : ∀ i, ((L1482Lo i).toQ : ℝ) ≤ ((L1482Cq i).toQ : ℝ) := by
  intro i
  have h : (L1482Lo i).toQ ≤ (L1482Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1482Hhi : ∀ i, ((L1482Cq i).toQ : ℝ) ≤ ((L1482Hi i).toQ : ℝ) := by
  intro i
  have h : (L1482Cq i).toQ ≤ (L1482Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1482Hwlo : ∀ i, ((L1482Cq i).toQ : ℝ) - ((L1482Lo i).toQ : ℝ) ≤ ((L1482Wq i).toQ : ℝ) := by
  intro i
  have h : (L1482Cq i).toQ - (L1482Lo i).toQ ≤ (L1482Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1482Hwhi : ∀ i, ((L1482Hi i).toQ : ℝ) - ((L1482Cq i).toQ : ℝ) ≤ ((L1482Wq i).toQ : ℝ) := by
  intro i
  have h : (L1482Hi i).toQ - (L1482Cq i).toQ ≤ (L1482Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1482Ctx : NLCtx L1482Cert :=
  mkCtx L1482Cert L1482Hlo L1482Hhi L1482Hwlo L1482Hwhi

/-- **The packed terminal accepts `L1482`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1482Term : pCheckTerm L1482W L1482Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1482TermPos : ∀ x ∈ L1482Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1482Ctx) L1482W_le L1482W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1482Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1482Shape pshapes_len)
    L1482Shape hpos hfoldPS L1482Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1482Bank {x : Fin 6 → ℝ} (hx : x ∈ L1482Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1482TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1483 -/

def L1483Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1483Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1483Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1483Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1483Cert : NLICert6 := mkRad2Cert L1483Lo L1483Hi L1483Cq L1483Wq

def L1483W : Fin 6 → PInt := rad2W L1483Cert

theorem L1483W_le : ∀ i, (L1483Cert.wq i).toQ ≤ (L1483W i).toQ := rad2W_le _

theorem L1483W_nonneg : ∀ i, 0 ≤ (L1483Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1483Wq i).toQ := by fin_cases i <;> norm_num [L1483Wq, QR.toQ]
  exact h

theorem L1483Shape : L1483Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1483Hlo : ∀ i, ((L1483Lo i).toQ : ℝ) ≤ ((L1483Cq i).toQ : ℝ) := by
  intro i
  have h : (L1483Lo i).toQ ≤ (L1483Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1483Hhi : ∀ i, ((L1483Cq i).toQ : ℝ) ≤ ((L1483Hi i).toQ : ℝ) := by
  intro i
  have h : (L1483Cq i).toQ ≤ (L1483Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1483Hwlo : ∀ i, ((L1483Cq i).toQ : ℝ) - ((L1483Lo i).toQ : ℝ) ≤ ((L1483Wq i).toQ : ℝ) := by
  intro i
  have h : (L1483Cq i).toQ - (L1483Lo i).toQ ≤ (L1483Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1483Hwhi : ∀ i, ((L1483Hi i).toQ : ℝ) - ((L1483Cq i).toQ : ℝ) ≤ ((L1483Wq i).toQ : ℝ) := by
  intro i
  have h : (L1483Hi i).toQ - (L1483Cq i).toQ ≤ (L1483Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1483Ctx : NLCtx L1483Cert :=
  mkCtx L1483Cert L1483Hlo L1483Hhi L1483Hwlo L1483Hwhi

/-- **The packed terminal accepts `L1483`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1483Term : pCheckTerm L1483W L1483Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1483TermPos : ∀ x ∈ L1483Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1483Ctx) L1483W_le L1483W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1483Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1483Shape pshapes_len)
    L1483Shape hpos hfoldPS L1483Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1483Bank {x : Fin 6 → ℝ} (hx : x ∈ L1483Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1483TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1484 -/

def L1484Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1484Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1484Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1484Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1484Cert : NLICert6 := mkRad2Cert L1484Lo L1484Hi L1484Cq L1484Wq

def L1484W : Fin 6 → PInt := rad2W L1484Cert

theorem L1484W_le : ∀ i, (L1484Cert.wq i).toQ ≤ (L1484W i).toQ := rad2W_le _

theorem L1484W_nonneg : ∀ i, 0 ≤ (L1484Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1484Wq i).toQ := by fin_cases i <;> norm_num [L1484Wq, QR.toQ]
  exact h

theorem L1484Shape : L1484Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1484Hlo : ∀ i, ((L1484Lo i).toQ : ℝ) ≤ ((L1484Cq i).toQ : ℝ) := by
  intro i
  have h : (L1484Lo i).toQ ≤ (L1484Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1484Hhi : ∀ i, ((L1484Cq i).toQ : ℝ) ≤ ((L1484Hi i).toQ : ℝ) := by
  intro i
  have h : (L1484Cq i).toQ ≤ (L1484Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1484Hwlo : ∀ i, ((L1484Cq i).toQ : ℝ) - ((L1484Lo i).toQ : ℝ) ≤ ((L1484Wq i).toQ : ℝ) := by
  intro i
  have h : (L1484Cq i).toQ - (L1484Lo i).toQ ≤ (L1484Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1484Hwhi : ∀ i, ((L1484Hi i).toQ : ℝ) - ((L1484Cq i).toQ : ℝ) ≤ ((L1484Wq i).toQ : ℝ) := by
  intro i
  have h : (L1484Hi i).toQ - (L1484Cq i).toQ ≤ (L1484Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1484Ctx : NLCtx L1484Cert :=
  mkCtx L1484Cert L1484Hlo L1484Hhi L1484Hwlo L1484Hwhi

/-- **The packed terminal accepts `L1484`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1484Term : pCheckTerm L1484W L1484Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1484TermPos : ∀ x ∈ L1484Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1484Ctx) L1484W_le L1484W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1484Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1484Shape pshapes_len)
    L1484Shape hpos hfoldPS L1484Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1484Bank {x : Fin 6 → ℝ} (hx : x ∈ L1484Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1484TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1485 -/

def L1485Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1485Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1485Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1485Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1485Cert : NLICert6 := mkRad2Cert L1485Lo L1485Hi L1485Cq L1485Wq

def L1485W : Fin 6 → PInt := rad2W L1485Cert

theorem L1485W_le : ∀ i, (L1485Cert.wq i).toQ ≤ (L1485W i).toQ := rad2W_le _

theorem L1485W_nonneg : ∀ i, 0 ≤ (L1485Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1485Wq i).toQ := by fin_cases i <;> norm_num [L1485Wq, QR.toQ]
  exact h

theorem L1485Shape : L1485Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1485Hlo : ∀ i, ((L1485Lo i).toQ : ℝ) ≤ ((L1485Cq i).toQ : ℝ) := by
  intro i
  have h : (L1485Lo i).toQ ≤ (L1485Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1485Hhi : ∀ i, ((L1485Cq i).toQ : ℝ) ≤ ((L1485Hi i).toQ : ℝ) := by
  intro i
  have h : (L1485Cq i).toQ ≤ (L1485Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1485Hwlo : ∀ i, ((L1485Cq i).toQ : ℝ) - ((L1485Lo i).toQ : ℝ) ≤ ((L1485Wq i).toQ : ℝ) := by
  intro i
  have h : (L1485Cq i).toQ - (L1485Lo i).toQ ≤ (L1485Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1485Hwhi : ∀ i, ((L1485Hi i).toQ : ℝ) - ((L1485Cq i).toQ : ℝ) ≤ ((L1485Wq i).toQ : ℝ) := by
  intro i
  have h : (L1485Hi i).toQ - (L1485Cq i).toQ ≤ (L1485Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1485Ctx : NLCtx L1485Cert :=
  mkCtx L1485Cert L1485Hlo L1485Hhi L1485Hwlo L1485Hwhi

/-- **The packed terminal accepts `L1485`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1485Term : pCheckTerm L1485W L1485Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1485TermPos : ∀ x ∈ L1485Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1485Ctx) L1485W_le L1485W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1485Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1485Shape pshapes_len)
    L1485Shape hpos hfoldPS L1485Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1485Bank {x : Fin 6 → ℝ} (hx : x ∈ L1485Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1485TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1486 -/

def L1486Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1486Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1486Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1486Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1486Cert : NLICert6 := mkRad2Cert L1486Lo L1486Hi L1486Cq L1486Wq

def L1486W : Fin 6 → PInt := rad2W L1486Cert

theorem L1486W_le : ∀ i, (L1486Cert.wq i).toQ ≤ (L1486W i).toQ := rad2W_le _

theorem L1486W_nonneg : ∀ i, 0 ≤ (L1486Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1486Wq i).toQ := by fin_cases i <;> norm_num [L1486Wq, QR.toQ]
  exact h

theorem L1486Shape : L1486Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1486Hlo : ∀ i, ((L1486Lo i).toQ : ℝ) ≤ ((L1486Cq i).toQ : ℝ) := by
  intro i
  have h : (L1486Lo i).toQ ≤ (L1486Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1486Hhi : ∀ i, ((L1486Cq i).toQ : ℝ) ≤ ((L1486Hi i).toQ : ℝ) := by
  intro i
  have h : (L1486Cq i).toQ ≤ (L1486Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1486Hwlo : ∀ i, ((L1486Cq i).toQ : ℝ) - ((L1486Lo i).toQ : ℝ) ≤ ((L1486Wq i).toQ : ℝ) := by
  intro i
  have h : (L1486Cq i).toQ - (L1486Lo i).toQ ≤ (L1486Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1486Hwhi : ∀ i, ((L1486Hi i).toQ : ℝ) - ((L1486Cq i).toQ : ℝ) ≤ ((L1486Wq i).toQ : ℝ) := by
  intro i
  have h : (L1486Hi i).toQ - (L1486Cq i).toQ ≤ (L1486Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1486Ctx : NLCtx L1486Cert :=
  mkCtx L1486Cert L1486Hlo L1486Hhi L1486Hwlo L1486Hwhi

/-- **The packed terminal accepts `L1486`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1486Term : pCheckTerm L1486W L1486Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1486TermPos : ∀ x ∈ L1486Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1486Ctx) L1486W_le L1486W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1486Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1486Shape pshapes_len)
    L1486Shape hpos hfoldPS L1486Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1486Bank {x : Fin 6 → ℝ} (hx : x ∈ L1486Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1486TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1487 -/

def L1487Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1487Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1487Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1487Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1487Cert : NLICert6 := mkRad2Cert L1487Lo L1487Hi L1487Cq L1487Wq

def L1487W : Fin 6 → PInt := rad2W L1487Cert

theorem L1487W_le : ∀ i, (L1487Cert.wq i).toQ ≤ (L1487W i).toQ := rad2W_le _

theorem L1487W_nonneg : ∀ i, 0 ≤ (L1487Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1487Wq i).toQ := by fin_cases i <;> norm_num [L1487Wq, QR.toQ]
  exact h

theorem L1487Shape : L1487Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1487Hlo : ∀ i, ((L1487Lo i).toQ : ℝ) ≤ ((L1487Cq i).toQ : ℝ) := by
  intro i
  have h : (L1487Lo i).toQ ≤ (L1487Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1487Hhi : ∀ i, ((L1487Cq i).toQ : ℝ) ≤ ((L1487Hi i).toQ : ℝ) := by
  intro i
  have h : (L1487Cq i).toQ ≤ (L1487Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1487Hwlo : ∀ i, ((L1487Cq i).toQ : ℝ) - ((L1487Lo i).toQ : ℝ) ≤ ((L1487Wq i).toQ : ℝ) := by
  intro i
  have h : (L1487Cq i).toQ - (L1487Lo i).toQ ≤ (L1487Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1487Hwhi : ∀ i, ((L1487Hi i).toQ : ℝ) - ((L1487Cq i).toQ : ℝ) ≤ ((L1487Wq i).toQ : ℝ) := by
  intro i
  have h : (L1487Hi i).toQ - (L1487Cq i).toQ ≤ (L1487Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1487Ctx : NLCtx L1487Cert :=
  mkCtx L1487Cert L1487Hlo L1487Hhi L1487Hwlo L1487Hwhi

/-- **The packed terminal accepts `L1487`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1487Term : pCheckTerm L1487W L1487Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1487TermPos : ∀ x ∈ L1487Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1487Ctx) L1487W_le L1487W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1487Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1487Shape pshapes_len)
    L1487Shape hpos hfoldPS L1487Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1487Bank {x : Fin 6 → ℝ} (hx : x ∈ L1487Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1487TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
