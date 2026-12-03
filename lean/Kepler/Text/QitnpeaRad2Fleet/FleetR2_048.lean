/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_048 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0768 -/

def L0768Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0768Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0768Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0768Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0768Cert : NLICert6 := mkRad2Cert L0768Lo L0768Hi L0768Cq L0768Wq

def L0768W : Fin 6 → PInt := rad2W L0768Cert

theorem L0768W_le : ∀ i, (L0768Cert.wq i).toQ ≤ (L0768W i).toQ := rad2W_le _

theorem L0768W_nonneg : ∀ i, 0 ≤ (L0768Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0768Wq i).toQ := by fin_cases i <;> norm_num [L0768Wq, QR.toQ]
  exact h

theorem L0768Shape : L0768Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0768Hlo : ∀ i, ((L0768Lo i).toQ : ℝ) ≤ ((L0768Cq i).toQ : ℝ) := by
  intro i
  have h : (L0768Lo i).toQ ≤ (L0768Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0768Hhi : ∀ i, ((L0768Cq i).toQ : ℝ) ≤ ((L0768Hi i).toQ : ℝ) := by
  intro i
  have h : (L0768Cq i).toQ ≤ (L0768Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0768Hwlo : ∀ i, ((L0768Cq i).toQ : ℝ) - ((L0768Lo i).toQ : ℝ) ≤ ((L0768Wq i).toQ : ℝ) := by
  intro i
  have h : (L0768Cq i).toQ - (L0768Lo i).toQ ≤ (L0768Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0768Hwhi : ∀ i, ((L0768Hi i).toQ : ℝ) - ((L0768Cq i).toQ : ℝ) ≤ ((L0768Wq i).toQ : ℝ) := by
  intro i
  have h : (L0768Hi i).toQ - (L0768Cq i).toQ ≤ (L0768Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0768Ctx : NLCtx L0768Cert :=
  mkCtx L0768Cert L0768Hlo L0768Hhi L0768Hwlo L0768Hwhi

/-- **The packed terminal accepts `L0768`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0768Term : pCheckTerm L0768W L0768Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0768TermPos : ∀ x ∈ L0768Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0768Ctx) L0768W_le L0768W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0768Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0768Shape pshapes_len)
    L0768Shape hpos hfoldPS L0768Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0768Bank {x : Fin 6 → ℝ} (hx : x ∈ L0768Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0768TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0769 -/

def L0769Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0769Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0769Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0769Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0769Cert : NLICert6 := mkRad2Cert L0769Lo L0769Hi L0769Cq L0769Wq

def L0769W : Fin 6 → PInt := rad2W L0769Cert

theorem L0769W_le : ∀ i, (L0769Cert.wq i).toQ ≤ (L0769W i).toQ := rad2W_le _

theorem L0769W_nonneg : ∀ i, 0 ≤ (L0769Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0769Wq i).toQ := by fin_cases i <;> norm_num [L0769Wq, QR.toQ]
  exact h

theorem L0769Shape : L0769Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0769Hlo : ∀ i, ((L0769Lo i).toQ : ℝ) ≤ ((L0769Cq i).toQ : ℝ) := by
  intro i
  have h : (L0769Lo i).toQ ≤ (L0769Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0769Hhi : ∀ i, ((L0769Cq i).toQ : ℝ) ≤ ((L0769Hi i).toQ : ℝ) := by
  intro i
  have h : (L0769Cq i).toQ ≤ (L0769Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0769Hwlo : ∀ i, ((L0769Cq i).toQ : ℝ) - ((L0769Lo i).toQ : ℝ) ≤ ((L0769Wq i).toQ : ℝ) := by
  intro i
  have h : (L0769Cq i).toQ - (L0769Lo i).toQ ≤ (L0769Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0769Hwhi : ∀ i, ((L0769Hi i).toQ : ℝ) - ((L0769Cq i).toQ : ℝ) ≤ ((L0769Wq i).toQ : ℝ) := by
  intro i
  have h : (L0769Hi i).toQ - (L0769Cq i).toQ ≤ (L0769Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0769Ctx : NLCtx L0769Cert :=
  mkCtx L0769Cert L0769Hlo L0769Hhi L0769Hwlo L0769Hwhi

/-- **The packed terminal accepts `L0769`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0769Term : pCheckTerm L0769W L0769Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0769TermPos : ∀ x ∈ L0769Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0769Ctx) L0769W_le L0769W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0769Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0769Shape pshapes_len)
    L0769Shape hpos hfoldPS L0769Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0769Bank {x : Fin 6 → ℝ} (hx : x ∈ L0769Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0769TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0770 -/

def L0770Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0770Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0770Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0770Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0770Cert : NLICert6 := mkRad2Cert L0770Lo L0770Hi L0770Cq L0770Wq

def L0770W : Fin 6 → PInt := rad2W L0770Cert

theorem L0770W_le : ∀ i, (L0770Cert.wq i).toQ ≤ (L0770W i).toQ := rad2W_le _

theorem L0770W_nonneg : ∀ i, 0 ≤ (L0770Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0770Wq i).toQ := by fin_cases i <;> norm_num [L0770Wq, QR.toQ]
  exact h

theorem L0770Shape : L0770Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0770Hlo : ∀ i, ((L0770Lo i).toQ : ℝ) ≤ ((L0770Cq i).toQ : ℝ) := by
  intro i
  have h : (L0770Lo i).toQ ≤ (L0770Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0770Hhi : ∀ i, ((L0770Cq i).toQ : ℝ) ≤ ((L0770Hi i).toQ : ℝ) := by
  intro i
  have h : (L0770Cq i).toQ ≤ (L0770Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0770Hwlo : ∀ i, ((L0770Cq i).toQ : ℝ) - ((L0770Lo i).toQ : ℝ) ≤ ((L0770Wq i).toQ : ℝ) := by
  intro i
  have h : (L0770Cq i).toQ - (L0770Lo i).toQ ≤ (L0770Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0770Hwhi : ∀ i, ((L0770Hi i).toQ : ℝ) - ((L0770Cq i).toQ : ℝ) ≤ ((L0770Wq i).toQ : ℝ) := by
  intro i
  have h : (L0770Hi i).toQ - (L0770Cq i).toQ ≤ (L0770Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0770Ctx : NLCtx L0770Cert :=
  mkCtx L0770Cert L0770Hlo L0770Hhi L0770Hwlo L0770Hwhi

/-- **The packed terminal accepts `L0770`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0770Term : pCheckTerm L0770W L0770Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0770TermPos : ∀ x ∈ L0770Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0770Ctx) L0770W_le L0770W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0770Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0770Shape pshapes_len)
    L0770Shape hpos hfoldPS L0770Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0770Bank {x : Fin 6 → ℝ} (hx : x ∈ L0770Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0770TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0771 -/

def L0771Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0771Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0771Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0771Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0771Cert : NLICert6 := mkRad2Cert L0771Lo L0771Hi L0771Cq L0771Wq

def L0771W : Fin 6 → PInt := rad2W L0771Cert

theorem L0771W_le : ∀ i, (L0771Cert.wq i).toQ ≤ (L0771W i).toQ := rad2W_le _

theorem L0771W_nonneg : ∀ i, 0 ≤ (L0771Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0771Wq i).toQ := by fin_cases i <;> norm_num [L0771Wq, QR.toQ]
  exact h

theorem L0771Shape : L0771Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0771Hlo : ∀ i, ((L0771Lo i).toQ : ℝ) ≤ ((L0771Cq i).toQ : ℝ) := by
  intro i
  have h : (L0771Lo i).toQ ≤ (L0771Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0771Hhi : ∀ i, ((L0771Cq i).toQ : ℝ) ≤ ((L0771Hi i).toQ : ℝ) := by
  intro i
  have h : (L0771Cq i).toQ ≤ (L0771Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0771Hwlo : ∀ i, ((L0771Cq i).toQ : ℝ) - ((L0771Lo i).toQ : ℝ) ≤ ((L0771Wq i).toQ : ℝ) := by
  intro i
  have h : (L0771Cq i).toQ - (L0771Lo i).toQ ≤ (L0771Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0771Hwhi : ∀ i, ((L0771Hi i).toQ : ℝ) - ((L0771Cq i).toQ : ℝ) ≤ ((L0771Wq i).toQ : ℝ) := by
  intro i
  have h : (L0771Hi i).toQ - (L0771Cq i).toQ ≤ (L0771Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0771Ctx : NLCtx L0771Cert :=
  mkCtx L0771Cert L0771Hlo L0771Hhi L0771Hwlo L0771Hwhi

/-- **The packed terminal accepts `L0771`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0771Term : pCheckTerm L0771W L0771Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0771TermPos : ∀ x ∈ L0771Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0771Ctx) L0771W_le L0771W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0771Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0771Shape pshapes_len)
    L0771Shape hpos hfoldPS L0771Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0771Bank {x : Fin 6 → ℝ} (hx : x ∈ L0771Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0771TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0772 -/

def L0772Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0772Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0772Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0772Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0772Cert : NLICert6 := mkRad2Cert L0772Lo L0772Hi L0772Cq L0772Wq

def L0772W : Fin 6 → PInt := rad2W L0772Cert

theorem L0772W_le : ∀ i, (L0772Cert.wq i).toQ ≤ (L0772W i).toQ := rad2W_le _

theorem L0772W_nonneg : ∀ i, 0 ≤ (L0772Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0772Wq i).toQ := by fin_cases i <;> norm_num [L0772Wq, QR.toQ]
  exact h

theorem L0772Shape : L0772Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0772Hlo : ∀ i, ((L0772Lo i).toQ : ℝ) ≤ ((L0772Cq i).toQ : ℝ) := by
  intro i
  have h : (L0772Lo i).toQ ≤ (L0772Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0772Hhi : ∀ i, ((L0772Cq i).toQ : ℝ) ≤ ((L0772Hi i).toQ : ℝ) := by
  intro i
  have h : (L0772Cq i).toQ ≤ (L0772Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0772Hwlo : ∀ i, ((L0772Cq i).toQ : ℝ) - ((L0772Lo i).toQ : ℝ) ≤ ((L0772Wq i).toQ : ℝ) := by
  intro i
  have h : (L0772Cq i).toQ - (L0772Lo i).toQ ≤ (L0772Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0772Hwhi : ∀ i, ((L0772Hi i).toQ : ℝ) - ((L0772Cq i).toQ : ℝ) ≤ ((L0772Wq i).toQ : ℝ) := by
  intro i
  have h : (L0772Hi i).toQ - (L0772Cq i).toQ ≤ (L0772Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0772Ctx : NLCtx L0772Cert :=
  mkCtx L0772Cert L0772Hlo L0772Hhi L0772Hwlo L0772Hwhi

/-- **The packed terminal accepts `L0772`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0772Term : pCheckTerm L0772W L0772Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0772TermPos : ∀ x ∈ L0772Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0772Ctx) L0772W_le L0772W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0772Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0772Shape pshapes_len)
    L0772Shape hpos hfoldPS L0772Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0772Bank {x : Fin 6 → ℝ} (hx : x ∈ L0772Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0772TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0773 -/

def L0773Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0773Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0773Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0773Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0773Cert : NLICert6 := mkRad2Cert L0773Lo L0773Hi L0773Cq L0773Wq

def L0773W : Fin 6 → PInt := rad2W L0773Cert

theorem L0773W_le : ∀ i, (L0773Cert.wq i).toQ ≤ (L0773W i).toQ := rad2W_le _

theorem L0773W_nonneg : ∀ i, 0 ≤ (L0773Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0773Wq i).toQ := by fin_cases i <;> norm_num [L0773Wq, QR.toQ]
  exact h

theorem L0773Shape : L0773Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0773Hlo : ∀ i, ((L0773Lo i).toQ : ℝ) ≤ ((L0773Cq i).toQ : ℝ) := by
  intro i
  have h : (L0773Lo i).toQ ≤ (L0773Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0773Hhi : ∀ i, ((L0773Cq i).toQ : ℝ) ≤ ((L0773Hi i).toQ : ℝ) := by
  intro i
  have h : (L0773Cq i).toQ ≤ (L0773Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0773Hwlo : ∀ i, ((L0773Cq i).toQ : ℝ) - ((L0773Lo i).toQ : ℝ) ≤ ((L0773Wq i).toQ : ℝ) := by
  intro i
  have h : (L0773Cq i).toQ - (L0773Lo i).toQ ≤ (L0773Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0773Hwhi : ∀ i, ((L0773Hi i).toQ : ℝ) - ((L0773Cq i).toQ : ℝ) ≤ ((L0773Wq i).toQ : ℝ) := by
  intro i
  have h : (L0773Hi i).toQ - (L0773Cq i).toQ ≤ (L0773Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0773Ctx : NLCtx L0773Cert :=
  mkCtx L0773Cert L0773Hlo L0773Hhi L0773Hwlo L0773Hwhi

/-- **The packed terminal accepts `L0773`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0773Term : pCheckTerm L0773W L0773Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0773TermPos : ∀ x ∈ L0773Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0773Ctx) L0773W_le L0773W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0773Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0773Shape pshapes_len)
    L0773Shape hpos hfoldPS L0773Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0773Bank {x : Fin 6 → ℝ} (hx : x ∈ L0773Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0773TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0774 -/

def L0774Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0774Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0774Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0774Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0774Cert : NLICert6 := mkRad2Cert L0774Lo L0774Hi L0774Cq L0774Wq

def L0774W : Fin 6 → PInt := rad2W L0774Cert

theorem L0774W_le : ∀ i, (L0774Cert.wq i).toQ ≤ (L0774W i).toQ := rad2W_le _

theorem L0774W_nonneg : ∀ i, 0 ≤ (L0774Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0774Wq i).toQ := by fin_cases i <;> norm_num [L0774Wq, QR.toQ]
  exact h

theorem L0774Shape : L0774Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0774Hlo : ∀ i, ((L0774Lo i).toQ : ℝ) ≤ ((L0774Cq i).toQ : ℝ) := by
  intro i
  have h : (L0774Lo i).toQ ≤ (L0774Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0774Hhi : ∀ i, ((L0774Cq i).toQ : ℝ) ≤ ((L0774Hi i).toQ : ℝ) := by
  intro i
  have h : (L0774Cq i).toQ ≤ (L0774Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0774Hwlo : ∀ i, ((L0774Cq i).toQ : ℝ) - ((L0774Lo i).toQ : ℝ) ≤ ((L0774Wq i).toQ : ℝ) := by
  intro i
  have h : (L0774Cq i).toQ - (L0774Lo i).toQ ≤ (L0774Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0774Hwhi : ∀ i, ((L0774Hi i).toQ : ℝ) - ((L0774Cq i).toQ : ℝ) ≤ ((L0774Wq i).toQ : ℝ) := by
  intro i
  have h : (L0774Hi i).toQ - (L0774Cq i).toQ ≤ (L0774Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0774Ctx : NLCtx L0774Cert :=
  mkCtx L0774Cert L0774Hlo L0774Hhi L0774Hwlo L0774Hwhi

/-- **The packed terminal accepts `L0774`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0774Term : pCheckTerm L0774W L0774Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0774TermPos : ∀ x ∈ L0774Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0774Ctx) L0774W_le L0774W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0774Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0774Shape pshapes_len)
    L0774Shape hpos hfoldPS L0774Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0774Bank {x : Fin 6 → ℝ} (hx : x ∈ L0774Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0774TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0775 -/

def L0775Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0775Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0775Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0775Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0775Cert : NLICert6 := mkRad2Cert L0775Lo L0775Hi L0775Cq L0775Wq

def L0775W : Fin 6 → PInt := rad2W L0775Cert

theorem L0775W_le : ∀ i, (L0775Cert.wq i).toQ ≤ (L0775W i).toQ := rad2W_le _

theorem L0775W_nonneg : ∀ i, 0 ≤ (L0775Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0775Wq i).toQ := by fin_cases i <;> norm_num [L0775Wq, QR.toQ]
  exact h

theorem L0775Shape : L0775Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0775Hlo : ∀ i, ((L0775Lo i).toQ : ℝ) ≤ ((L0775Cq i).toQ : ℝ) := by
  intro i
  have h : (L0775Lo i).toQ ≤ (L0775Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0775Hhi : ∀ i, ((L0775Cq i).toQ : ℝ) ≤ ((L0775Hi i).toQ : ℝ) := by
  intro i
  have h : (L0775Cq i).toQ ≤ (L0775Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0775Hwlo : ∀ i, ((L0775Cq i).toQ : ℝ) - ((L0775Lo i).toQ : ℝ) ≤ ((L0775Wq i).toQ : ℝ) := by
  intro i
  have h : (L0775Cq i).toQ - (L0775Lo i).toQ ≤ (L0775Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0775Hwhi : ∀ i, ((L0775Hi i).toQ : ℝ) - ((L0775Cq i).toQ : ℝ) ≤ ((L0775Wq i).toQ : ℝ) := by
  intro i
  have h : (L0775Hi i).toQ - (L0775Cq i).toQ ≤ (L0775Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0775Ctx : NLCtx L0775Cert :=
  mkCtx L0775Cert L0775Hlo L0775Hhi L0775Hwlo L0775Hwhi

/-- **The packed terminal accepts `L0775`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0775Term : pCheckTerm L0775W L0775Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0775TermPos : ∀ x ∈ L0775Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0775Ctx) L0775W_le L0775W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0775Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0775Shape pshapes_len)
    L0775Shape hpos hfoldPS L0775Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0775Bank {x : Fin 6 → ℝ} (hx : x ∈ L0775Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0775TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0776 -/

def L0776Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0776Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0776Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0776Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0776Cert : NLICert6 := mkRad2Cert L0776Lo L0776Hi L0776Cq L0776Wq

def L0776W : Fin 6 → PInt := rad2W L0776Cert

theorem L0776W_le : ∀ i, (L0776Cert.wq i).toQ ≤ (L0776W i).toQ := rad2W_le _

theorem L0776W_nonneg : ∀ i, 0 ≤ (L0776Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0776Wq i).toQ := by fin_cases i <;> norm_num [L0776Wq, QR.toQ]
  exact h

theorem L0776Shape : L0776Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0776Hlo : ∀ i, ((L0776Lo i).toQ : ℝ) ≤ ((L0776Cq i).toQ : ℝ) := by
  intro i
  have h : (L0776Lo i).toQ ≤ (L0776Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0776Hhi : ∀ i, ((L0776Cq i).toQ : ℝ) ≤ ((L0776Hi i).toQ : ℝ) := by
  intro i
  have h : (L0776Cq i).toQ ≤ (L0776Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0776Hwlo : ∀ i, ((L0776Cq i).toQ : ℝ) - ((L0776Lo i).toQ : ℝ) ≤ ((L0776Wq i).toQ : ℝ) := by
  intro i
  have h : (L0776Cq i).toQ - (L0776Lo i).toQ ≤ (L0776Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0776Hwhi : ∀ i, ((L0776Hi i).toQ : ℝ) - ((L0776Cq i).toQ : ℝ) ≤ ((L0776Wq i).toQ : ℝ) := by
  intro i
  have h : (L0776Hi i).toQ - (L0776Cq i).toQ ≤ (L0776Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0776Ctx : NLCtx L0776Cert :=
  mkCtx L0776Cert L0776Hlo L0776Hhi L0776Hwlo L0776Hwhi

/-- **The packed terminal accepts `L0776`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0776Term : pCheckTerm L0776W L0776Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0776TermPos : ∀ x ∈ L0776Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0776Ctx) L0776W_le L0776W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0776Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0776Shape pshapes_len)
    L0776Shape hpos hfoldPS L0776Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0776Bank {x : Fin 6 → ℝ} (hx : x ∈ L0776Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0776TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0777 -/

def L0777Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0777Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0777Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0777Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0777Cert : NLICert6 := mkRad2Cert L0777Lo L0777Hi L0777Cq L0777Wq

def L0777W : Fin 6 → PInt := rad2W L0777Cert

theorem L0777W_le : ∀ i, (L0777Cert.wq i).toQ ≤ (L0777W i).toQ := rad2W_le _

theorem L0777W_nonneg : ∀ i, 0 ≤ (L0777Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0777Wq i).toQ := by fin_cases i <;> norm_num [L0777Wq, QR.toQ]
  exact h

theorem L0777Shape : L0777Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0777Hlo : ∀ i, ((L0777Lo i).toQ : ℝ) ≤ ((L0777Cq i).toQ : ℝ) := by
  intro i
  have h : (L0777Lo i).toQ ≤ (L0777Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0777Hhi : ∀ i, ((L0777Cq i).toQ : ℝ) ≤ ((L0777Hi i).toQ : ℝ) := by
  intro i
  have h : (L0777Cq i).toQ ≤ (L0777Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0777Hwlo : ∀ i, ((L0777Cq i).toQ : ℝ) - ((L0777Lo i).toQ : ℝ) ≤ ((L0777Wq i).toQ : ℝ) := by
  intro i
  have h : (L0777Cq i).toQ - (L0777Lo i).toQ ≤ (L0777Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0777Hwhi : ∀ i, ((L0777Hi i).toQ : ℝ) - ((L0777Cq i).toQ : ℝ) ≤ ((L0777Wq i).toQ : ℝ) := by
  intro i
  have h : (L0777Hi i).toQ - (L0777Cq i).toQ ≤ (L0777Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0777Ctx : NLCtx L0777Cert :=
  mkCtx L0777Cert L0777Hlo L0777Hhi L0777Hwlo L0777Hwhi

/-- **The packed terminal accepts `L0777`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0777Term : pCheckTerm L0777W L0777Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0777TermPos : ∀ x ∈ L0777Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0777Ctx) L0777W_le L0777W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0777Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0777Shape pshapes_len)
    L0777Shape hpos hfoldPS L0777Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0777Bank {x : Fin 6 → ℝ} (hx : x ∈ L0777Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0777TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0778 -/

def L0778Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0778Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0778Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0778Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0778Cert : NLICert6 := mkRad2Cert L0778Lo L0778Hi L0778Cq L0778Wq

def L0778W : Fin 6 → PInt := rad2W L0778Cert

theorem L0778W_le : ∀ i, (L0778Cert.wq i).toQ ≤ (L0778W i).toQ := rad2W_le _

theorem L0778W_nonneg : ∀ i, 0 ≤ (L0778Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0778Wq i).toQ := by fin_cases i <;> norm_num [L0778Wq, QR.toQ]
  exact h

theorem L0778Shape : L0778Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0778Hlo : ∀ i, ((L0778Lo i).toQ : ℝ) ≤ ((L0778Cq i).toQ : ℝ) := by
  intro i
  have h : (L0778Lo i).toQ ≤ (L0778Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0778Hhi : ∀ i, ((L0778Cq i).toQ : ℝ) ≤ ((L0778Hi i).toQ : ℝ) := by
  intro i
  have h : (L0778Cq i).toQ ≤ (L0778Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0778Hwlo : ∀ i, ((L0778Cq i).toQ : ℝ) - ((L0778Lo i).toQ : ℝ) ≤ ((L0778Wq i).toQ : ℝ) := by
  intro i
  have h : (L0778Cq i).toQ - (L0778Lo i).toQ ≤ (L0778Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0778Hwhi : ∀ i, ((L0778Hi i).toQ : ℝ) - ((L0778Cq i).toQ : ℝ) ≤ ((L0778Wq i).toQ : ℝ) := by
  intro i
  have h : (L0778Hi i).toQ - (L0778Cq i).toQ ≤ (L0778Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0778Ctx : NLCtx L0778Cert :=
  mkCtx L0778Cert L0778Hlo L0778Hhi L0778Hwlo L0778Hwhi

/-- **The packed terminal accepts `L0778`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0778Term : pCheckTerm L0778W L0778Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0778TermPos : ∀ x ∈ L0778Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0778Ctx) L0778W_le L0778W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0778Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0778Shape pshapes_len)
    L0778Shape hpos hfoldPS L0778Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0778Bank {x : Fin 6 → ℝ} (hx : x ∈ L0778Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0778TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0779 -/

def L0779Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0779Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0779Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0779Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0779Cert : NLICert6 := mkRad2Cert L0779Lo L0779Hi L0779Cq L0779Wq

def L0779W : Fin 6 → PInt := rad2W L0779Cert

theorem L0779W_le : ∀ i, (L0779Cert.wq i).toQ ≤ (L0779W i).toQ := rad2W_le _

theorem L0779W_nonneg : ∀ i, 0 ≤ (L0779Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0779Wq i).toQ := by fin_cases i <;> norm_num [L0779Wq, QR.toQ]
  exact h

theorem L0779Shape : L0779Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0779Hlo : ∀ i, ((L0779Lo i).toQ : ℝ) ≤ ((L0779Cq i).toQ : ℝ) := by
  intro i
  have h : (L0779Lo i).toQ ≤ (L0779Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0779Hhi : ∀ i, ((L0779Cq i).toQ : ℝ) ≤ ((L0779Hi i).toQ : ℝ) := by
  intro i
  have h : (L0779Cq i).toQ ≤ (L0779Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0779Hwlo : ∀ i, ((L0779Cq i).toQ : ℝ) - ((L0779Lo i).toQ : ℝ) ≤ ((L0779Wq i).toQ : ℝ) := by
  intro i
  have h : (L0779Cq i).toQ - (L0779Lo i).toQ ≤ (L0779Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0779Hwhi : ∀ i, ((L0779Hi i).toQ : ℝ) - ((L0779Cq i).toQ : ℝ) ≤ ((L0779Wq i).toQ : ℝ) := by
  intro i
  have h : (L0779Hi i).toQ - (L0779Cq i).toQ ≤ (L0779Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0779Ctx : NLCtx L0779Cert :=
  mkCtx L0779Cert L0779Hlo L0779Hhi L0779Hwlo L0779Hwhi

/-- **The packed terminal accepts `L0779`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0779Term : pCheckTerm L0779W L0779Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0779TermPos : ∀ x ∈ L0779Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0779Ctx) L0779W_le L0779W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0779Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0779Shape pshapes_len)
    L0779Shape hpos hfoldPS L0779Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0779Bank {x : Fin 6 → ℝ} (hx : x ∈ L0779Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0779TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0780 -/

def L0780Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0780Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0780Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0780Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0780Cert : NLICert6 := mkRad2Cert L0780Lo L0780Hi L0780Cq L0780Wq

def L0780W : Fin 6 → PInt := rad2W L0780Cert

theorem L0780W_le : ∀ i, (L0780Cert.wq i).toQ ≤ (L0780W i).toQ := rad2W_le _

theorem L0780W_nonneg : ∀ i, 0 ≤ (L0780Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0780Wq i).toQ := by fin_cases i <;> norm_num [L0780Wq, QR.toQ]
  exact h

theorem L0780Shape : L0780Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0780Hlo : ∀ i, ((L0780Lo i).toQ : ℝ) ≤ ((L0780Cq i).toQ : ℝ) := by
  intro i
  have h : (L0780Lo i).toQ ≤ (L0780Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0780Hhi : ∀ i, ((L0780Cq i).toQ : ℝ) ≤ ((L0780Hi i).toQ : ℝ) := by
  intro i
  have h : (L0780Cq i).toQ ≤ (L0780Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0780Hwlo : ∀ i, ((L0780Cq i).toQ : ℝ) - ((L0780Lo i).toQ : ℝ) ≤ ((L0780Wq i).toQ : ℝ) := by
  intro i
  have h : (L0780Cq i).toQ - (L0780Lo i).toQ ≤ (L0780Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0780Hwhi : ∀ i, ((L0780Hi i).toQ : ℝ) - ((L0780Cq i).toQ : ℝ) ≤ ((L0780Wq i).toQ : ℝ) := by
  intro i
  have h : (L0780Hi i).toQ - (L0780Cq i).toQ ≤ (L0780Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0780Ctx : NLCtx L0780Cert :=
  mkCtx L0780Cert L0780Hlo L0780Hhi L0780Hwlo L0780Hwhi

/-- **The packed terminal accepts `L0780`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0780Term : pCheckTerm L0780W L0780Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0780TermPos : ∀ x ∈ L0780Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0780Ctx) L0780W_le L0780W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0780Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0780Shape pshapes_len)
    L0780Shape hpos hfoldPS L0780Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0780Bank {x : Fin 6 → ℝ} (hx : x ∈ L0780Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0780TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0781 -/

def L0781Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0781Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0781Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0781Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0781Cert : NLICert6 := mkRad2Cert L0781Lo L0781Hi L0781Cq L0781Wq

def L0781W : Fin 6 → PInt := rad2W L0781Cert

theorem L0781W_le : ∀ i, (L0781Cert.wq i).toQ ≤ (L0781W i).toQ := rad2W_le _

theorem L0781W_nonneg : ∀ i, 0 ≤ (L0781Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0781Wq i).toQ := by fin_cases i <;> norm_num [L0781Wq, QR.toQ]
  exact h

theorem L0781Shape : L0781Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0781Hlo : ∀ i, ((L0781Lo i).toQ : ℝ) ≤ ((L0781Cq i).toQ : ℝ) := by
  intro i
  have h : (L0781Lo i).toQ ≤ (L0781Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0781Hhi : ∀ i, ((L0781Cq i).toQ : ℝ) ≤ ((L0781Hi i).toQ : ℝ) := by
  intro i
  have h : (L0781Cq i).toQ ≤ (L0781Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0781Hwlo : ∀ i, ((L0781Cq i).toQ : ℝ) - ((L0781Lo i).toQ : ℝ) ≤ ((L0781Wq i).toQ : ℝ) := by
  intro i
  have h : (L0781Cq i).toQ - (L0781Lo i).toQ ≤ (L0781Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0781Hwhi : ∀ i, ((L0781Hi i).toQ : ℝ) - ((L0781Cq i).toQ : ℝ) ≤ ((L0781Wq i).toQ : ℝ) := by
  intro i
  have h : (L0781Hi i).toQ - (L0781Cq i).toQ ≤ (L0781Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0781Ctx : NLCtx L0781Cert :=
  mkCtx L0781Cert L0781Hlo L0781Hhi L0781Hwlo L0781Hwhi

/-- **The packed terminal accepts `L0781`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0781Term : pCheckTerm L0781W L0781Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0781TermPos : ∀ x ∈ L0781Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0781Ctx) L0781W_le L0781W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0781Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0781Shape pshapes_len)
    L0781Shape hpos hfoldPS L0781Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0781Bank {x : Fin 6 → ℝ} (hx : x ∈ L0781Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0781TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0782 -/

def L0782Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0782Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0782Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0782Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0782Cert : NLICert6 := mkRad2Cert L0782Lo L0782Hi L0782Cq L0782Wq

def L0782W : Fin 6 → PInt := rad2W L0782Cert

theorem L0782W_le : ∀ i, (L0782Cert.wq i).toQ ≤ (L0782W i).toQ := rad2W_le _

theorem L0782W_nonneg : ∀ i, 0 ≤ (L0782Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0782Wq i).toQ := by fin_cases i <;> norm_num [L0782Wq, QR.toQ]
  exact h

theorem L0782Shape : L0782Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0782Hlo : ∀ i, ((L0782Lo i).toQ : ℝ) ≤ ((L0782Cq i).toQ : ℝ) := by
  intro i
  have h : (L0782Lo i).toQ ≤ (L0782Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0782Hhi : ∀ i, ((L0782Cq i).toQ : ℝ) ≤ ((L0782Hi i).toQ : ℝ) := by
  intro i
  have h : (L0782Cq i).toQ ≤ (L0782Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0782Hwlo : ∀ i, ((L0782Cq i).toQ : ℝ) - ((L0782Lo i).toQ : ℝ) ≤ ((L0782Wq i).toQ : ℝ) := by
  intro i
  have h : (L0782Cq i).toQ - (L0782Lo i).toQ ≤ (L0782Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0782Hwhi : ∀ i, ((L0782Hi i).toQ : ℝ) - ((L0782Cq i).toQ : ℝ) ≤ ((L0782Wq i).toQ : ℝ) := by
  intro i
  have h : (L0782Hi i).toQ - (L0782Cq i).toQ ≤ (L0782Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0782Ctx : NLCtx L0782Cert :=
  mkCtx L0782Cert L0782Hlo L0782Hhi L0782Hwlo L0782Hwhi

/-- **The packed terminal accepts `L0782`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0782Term : pCheckTerm L0782W L0782Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0782TermPos : ∀ x ∈ L0782Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0782Ctx) L0782W_le L0782W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0782Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0782Shape pshapes_len)
    L0782Shape hpos hfoldPS L0782Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0782Bank {x : Fin 6 → ℝ} (hx : x ∈ L0782Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0782TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0783 -/

def L0783Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0783Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0783Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0783Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0783Cert : NLICert6 := mkRad2Cert L0783Lo L0783Hi L0783Cq L0783Wq

def L0783W : Fin 6 → PInt := rad2W L0783Cert

theorem L0783W_le : ∀ i, (L0783Cert.wq i).toQ ≤ (L0783W i).toQ := rad2W_le _

theorem L0783W_nonneg : ∀ i, 0 ≤ (L0783Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0783Wq i).toQ := by fin_cases i <;> norm_num [L0783Wq, QR.toQ]
  exact h

theorem L0783Shape : L0783Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0783Hlo : ∀ i, ((L0783Lo i).toQ : ℝ) ≤ ((L0783Cq i).toQ : ℝ) := by
  intro i
  have h : (L0783Lo i).toQ ≤ (L0783Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0783Hhi : ∀ i, ((L0783Cq i).toQ : ℝ) ≤ ((L0783Hi i).toQ : ℝ) := by
  intro i
  have h : (L0783Cq i).toQ ≤ (L0783Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0783Hwlo : ∀ i, ((L0783Cq i).toQ : ℝ) - ((L0783Lo i).toQ : ℝ) ≤ ((L0783Wq i).toQ : ℝ) := by
  intro i
  have h : (L0783Cq i).toQ - (L0783Lo i).toQ ≤ (L0783Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0783Hwhi : ∀ i, ((L0783Hi i).toQ : ℝ) - ((L0783Cq i).toQ : ℝ) ≤ ((L0783Wq i).toQ : ℝ) := by
  intro i
  have h : (L0783Hi i).toQ - (L0783Cq i).toQ ≤ (L0783Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0783Ctx : NLCtx L0783Cert :=
  mkCtx L0783Cert L0783Hlo L0783Hhi L0783Hwlo L0783Hwhi

/-- **The packed terminal accepts `L0783`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0783Term : pCheckTerm L0783W L0783Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0783TermPos : ∀ x ∈ L0783Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0783Ctx) L0783W_le L0783W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0783Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0783Shape pshapes_len)
    L0783Shape hpos hfoldPS L0783Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0783Bank {x : Fin 6 → ℝ} (hx : x ∈ L0783Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0783TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
