/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_015 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0240 -/

def L0240Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0240Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0240Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0240Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0240Cert : NLICert6 := mkRad2Cert L0240Lo L0240Hi L0240Cq L0240Wq

def L0240W : Fin 6 → PInt := rad2W L0240Cert

theorem L0240W_le : ∀ i, (L0240Cert.wq i).toQ ≤ (L0240W i).toQ := rad2W_le _

theorem L0240W_nonneg : ∀ i, 0 ≤ (L0240Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0240Wq i).toQ := by fin_cases i <;> norm_num [L0240Wq, QR.toQ]
  exact h

theorem L0240Shape : L0240Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0240Hlo : ∀ i, ((L0240Lo i).toQ : ℝ) ≤ ((L0240Cq i).toQ : ℝ) := by
  intro i
  have h : (L0240Lo i).toQ ≤ (L0240Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0240Hhi : ∀ i, ((L0240Cq i).toQ : ℝ) ≤ ((L0240Hi i).toQ : ℝ) := by
  intro i
  have h : (L0240Cq i).toQ ≤ (L0240Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0240Hwlo : ∀ i, ((L0240Cq i).toQ : ℝ) - ((L0240Lo i).toQ : ℝ) ≤ ((L0240Wq i).toQ : ℝ) := by
  intro i
  have h : (L0240Cq i).toQ - (L0240Lo i).toQ ≤ (L0240Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0240Hwhi : ∀ i, ((L0240Hi i).toQ : ℝ) - ((L0240Cq i).toQ : ℝ) ≤ ((L0240Wq i).toQ : ℝ) := by
  intro i
  have h : (L0240Hi i).toQ - (L0240Cq i).toQ ≤ (L0240Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0240Ctx : NLCtx L0240Cert :=
  mkCtx L0240Cert L0240Hlo L0240Hhi L0240Hwlo L0240Hwhi

/-- **The packed terminal accepts `L0240`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0240Term : pCheckTerm L0240W L0240Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0240TermPos : ∀ x ∈ L0240Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0240Ctx) L0240W_le L0240W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0240Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0240Shape pshapes_len)
    L0240Shape hpos hfoldPS L0240Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0240Bank {x : Fin 6 → ℝ} (hx : x ∈ L0240Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0240TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0241 -/

def L0241Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0241Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0241Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0241Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0241Cert : NLICert6 := mkRad2Cert L0241Lo L0241Hi L0241Cq L0241Wq

def L0241W : Fin 6 → PInt := rad2W L0241Cert

theorem L0241W_le : ∀ i, (L0241Cert.wq i).toQ ≤ (L0241W i).toQ := rad2W_le _

theorem L0241W_nonneg : ∀ i, 0 ≤ (L0241Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0241Wq i).toQ := by fin_cases i <;> norm_num [L0241Wq, QR.toQ]
  exact h

theorem L0241Shape : L0241Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0241Hlo : ∀ i, ((L0241Lo i).toQ : ℝ) ≤ ((L0241Cq i).toQ : ℝ) := by
  intro i
  have h : (L0241Lo i).toQ ≤ (L0241Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0241Hhi : ∀ i, ((L0241Cq i).toQ : ℝ) ≤ ((L0241Hi i).toQ : ℝ) := by
  intro i
  have h : (L0241Cq i).toQ ≤ (L0241Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0241Hwlo : ∀ i, ((L0241Cq i).toQ : ℝ) - ((L0241Lo i).toQ : ℝ) ≤ ((L0241Wq i).toQ : ℝ) := by
  intro i
  have h : (L0241Cq i).toQ - (L0241Lo i).toQ ≤ (L0241Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0241Hwhi : ∀ i, ((L0241Hi i).toQ : ℝ) - ((L0241Cq i).toQ : ℝ) ≤ ((L0241Wq i).toQ : ℝ) := by
  intro i
  have h : (L0241Hi i).toQ - (L0241Cq i).toQ ≤ (L0241Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0241Ctx : NLCtx L0241Cert :=
  mkCtx L0241Cert L0241Hlo L0241Hhi L0241Hwlo L0241Hwhi

/-- **The packed terminal accepts `L0241`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0241Term : pCheckTerm L0241W L0241Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0241TermPos : ∀ x ∈ L0241Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0241Ctx) L0241W_le L0241W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0241Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0241Shape pshapes_len)
    L0241Shape hpos hfoldPS L0241Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0241Bank {x : Fin 6 → ℝ} (hx : x ∈ L0241Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0241TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0242 -/

def L0242Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0242Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0242Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0242Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0242Cert : NLICert6 := mkRad2Cert L0242Lo L0242Hi L0242Cq L0242Wq

def L0242W : Fin 6 → PInt := rad2W L0242Cert

theorem L0242W_le : ∀ i, (L0242Cert.wq i).toQ ≤ (L0242W i).toQ := rad2W_le _

theorem L0242W_nonneg : ∀ i, 0 ≤ (L0242Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0242Wq i).toQ := by fin_cases i <;> norm_num [L0242Wq, QR.toQ]
  exact h

theorem L0242Shape : L0242Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0242Hlo : ∀ i, ((L0242Lo i).toQ : ℝ) ≤ ((L0242Cq i).toQ : ℝ) := by
  intro i
  have h : (L0242Lo i).toQ ≤ (L0242Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0242Hhi : ∀ i, ((L0242Cq i).toQ : ℝ) ≤ ((L0242Hi i).toQ : ℝ) := by
  intro i
  have h : (L0242Cq i).toQ ≤ (L0242Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0242Hwlo : ∀ i, ((L0242Cq i).toQ : ℝ) - ((L0242Lo i).toQ : ℝ) ≤ ((L0242Wq i).toQ : ℝ) := by
  intro i
  have h : (L0242Cq i).toQ - (L0242Lo i).toQ ≤ (L0242Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0242Hwhi : ∀ i, ((L0242Hi i).toQ : ℝ) - ((L0242Cq i).toQ : ℝ) ≤ ((L0242Wq i).toQ : ℝ) := by
  intro i
  have h : (L0242Hi i).toQ - (L0242Cq i).toQ ≤ (L0242Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0242Ctx : NLCtx L0242Cert :=
  mkCtx L0242Cert L0242Hlo L0242Hhi L0242Hwlo L0242Hwhi

/-- **The packed terminal accepts `L0242`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0242Term : pCheckTerm L0242W L0242Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0242TermPos : ∀ x ∈ L0242Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0242Ctx) L0242W_le L0242W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0242Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0242Shape pshapes_len)
    L0242Shape hpos hfoldPS L0242Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0242Bank {x : Fin 6 → ℝ} (hx : x ∈ L0242Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0242TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0243 -/

def L0243Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0243Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0243Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0243Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0243Cert : NLICert6 := mkRad2Cert L0243Lo L0243Hi L0243Cq L0243Wq

def L0243W : Fin 6 → PInt := rad2W L0243Cert

theorem L0243W_le : ∀ i, (L0243Cert.wq i).toQ ≤ (L0243W i).toQ := rad2W_le _

theorem L0243W_nonneg : ∀ i, 0 ≤ (L0243Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0243Wq i).toQ := by fin_cases i <;> norm_num [L0243Wq, QR.toQ]
  exact h

theorem L0243Shape : L0243Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0243Hlo : ∀ i, ((L0243Lo i).toQ : ℝ) ≤ ((L0243Cq i).toQ : ℝ) := by
  intro i
  have h : (L0243Lo i).toQ ≤ (L0243Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0243Hhi : ∀ i, ((L0243Cq i).toQ : ℝ) ≤ ((L0243Hi i).toQ : ℝ) := by
  intro i
  have h : (L0243Cq i).toQ ≤ (L0243Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0243Hwlo : ∀ i, ((L0243Cq i).toQ : ℝ) - ((L0243Lo i).toQ : ℝ) ≤ ((L0243Wq i).toQ : ℝ) := by
  intro i
  have h : (L0243Cq i).toQ - (L0243Lo i).toQ ≤ (L0243Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0243Hwhi : ∀ i, ((L0243Hi i).toQ : ℝ) - ((L0243Cq i).toQ : ℝ) ≤ ((L0243Wq i).toQ : ℝ) := by
  intro i
  have h : (L0243Hi i).toQ - (L0243Cq i).toQ ≤ (L0243Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0243Ctx : NLCtx L0243Cert :=
  mkCtx L0243Cert L0243Hlo L0243Hhi L0243Hwlo L0243Hwhi

/-- **The packed terminal accepts `L0243`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0243Term : pCheckTerm L0243W L0243Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0243TermPos : ∀ x ∈ L0243Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0243Ctx) L0243W_le L0243W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0243Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0243Shape pshapes_len)
    L0243Shape hpos hfoldPS L0243Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0243Bank {x : Fin 6 → ℝ} (hx : x ∈ L0243Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0243TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0244 -/

def L0244Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0244Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0244Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0244Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0244Cert : NLICert6 := mkRad2Cert L0244Lo L0244Hi L0244Cq L0244Wq

def L0244W : Fin 6 → PInt := rad2W L0244Cert

theorem L0244W_le : ∀ i, (L0244Cert.wq i).toQ ≤ (L0244W i).toQ := rad2W_le _

theorem L0244W_nonneg : ∀ i, 0 ≤ (L0244Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0244Wq i).toQ := by fin_cases i <;> norm_num [L0244Wq, QR.toQ]
  exact h

theorem L0244Shape : L0244Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0244Hlo : ∀ i, ((L0244Lo i).toQ : ℝ) ≤ ((L0244Cq i).toQ : ℝ) := by
  intro i
  have h : (L0244Lo i).toQ ≤ (L0244Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0244Hhi : ∀ i, ((L0244Cq i).toQ : ℝ) ≤ ((L0244Hi i).toQ : ℝ) := by
  intro i
  have h : (L0244Cq i).toQ ≤ (L0244Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0244Hwlo : ∀ i, ((L0244Cq i).toQ : ℝ) - ((L0244Lo i).toQ : ℝ) ≤ ((L0244Wq i).toQ : ℝ) := by
  intro i
  have h : (L0244Cq i).toQ - (L0244Lo i).toQ ≤ (L0244Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0244Hwhi : ∀ i, ((L0244Hi i).toQ : ℝ) - ((L0244Cq i).toQ : ℝ) ≤ ((L0244Wq i).toQ : ℝ) := by
  intro i
  have h : (L0244Hi i).toQ - (L0244Cq i).toQ ≤ (L0244Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0244Ctx : NLCtx L0244Cert :=
  mkCtx L0244Cert L0244Hlo L0244Hhi L0244Hwlo L0244Hwhi

/-- **The packed terminal accepts `L0244`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0244Term : pCheckTerm L0244W L0244Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0244TermPos : ∀ x ∈ L0244Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0244Ctx) L0244W_le L0244W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0244Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0244Shape pshapes_len)
    L0244Shape hpos hfoldPS L0244Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0244Bank {x : Fin 6 → ℝ} (hx : x ∈ L0244Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0244TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0245 -/

def L0245Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0245Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0245Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0245Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0245Cert : NLICert6 := mkRad2Cert L0245Lo L0245Hi L0245Cq L0245Wq

def L0245W : Fin 6 → PInt := rad2W L0245Cert

theorem L0245W_le : ∀ i, (L0245Cert.wq i).toQ ≤ (L0245W i).toQ := rad2W_le _

theorem L0245W_nonneg : ∀ i, 0 ≤ (L0245Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0245Wq i).toQ := by fin_cases i <;> norm_num [L0245Wq, QR.toQ]
  exact h

theorem L0245Shape : L0245Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0245Hlo : ∀ i, ((L0245Lo i).toQ : ℝ) ≤ ((L0245Cq i).toQ : ℝ) := by
  intro i
  have h : (L0245Lo i).toQ ≤ (L0245Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0245Hhi : ∀ i, ((L0245Cq i).toQ : ℝ) ≤ ((L0245Hi i).toQ : ℝ) := by
  intro i
  have h : (L0245Cq i).toQ ≤ (L0245Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0245Hwlo : ∀ i, ((L0245Cq i).toQ : ℝ) - ((L0245Lo i).toQ : ℝ) ≤ ((L0245Wq i).toQ : ℝ) := by
  intro i
  have h : (L0245Cq i).toQ - (L0245Lo i).toQ ≤ (L0245Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0245Hwhi : ∀ i, ((L0245Hi i).toQ : ℝ) - ((L0245Cq i).toQ : ℝ) ≤ ((L0245Wq i).toQ : ℝ) := by
  intro i
  have h : (L0245Hi i).toQ - (L0245Cq i).toQ ≤ (L0245Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0245Ctx : NLCtx L0245Cert :=
  mkCtx L0245Cert L0245Hlo L0245Hhi L0245Hwlo L0245Hwhi

/-- **The packed terminal accepts `L0245`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0245Term : pCheckTerm L0245W L0245Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0245TermPos : ∀ x ∈ L0245Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0245Ctx) L0245W_le L0245W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0245Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0245Shape pshapes_len)
    L0245Shape hpos hfoldPS L0245Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0245Bank {x : Fin 6 → ℝ} (hx : x ∈ L0245Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0245TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0246 -/

def L0246Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0246Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0246Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0246Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0246Cert : NLICert6 := mkRad2Cert L0246Lo L0246Hi L0246Cq L0246Wq

def L0246W : Fin 6 → PInt := rad2W L0246Cert

theorem L0246W_le : ∀ i, (L0246Cert.wq i).toQ ≤ (L0246W i).toQ := rad2W_le _

theorem L0246W_nonneg : ∀ i, 0 ≤ (L0246Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0246Wq i).toQ := by fin_cases i <;> norm_num [L0246Wq, QR.toQ]
  exact h

theorem L0246Shape : L0246Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0246Hlo : ∀ i, ((L0246Lo i).toQ : ℝ) ≤ ((L0246Cq i).toQ : ℝ) := by
  intro i
  have h : (L0246Lo i).toQ ≤ (L0246Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0246Hhi : ∀ i, ((L0246Cq i).toQ : ℝ) ≤ ((L0246Hi i).toQ : ℝ) := by
  intro i
  have h : (L0246Cq i).toQ ≤ (L0246Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0246Hwlo : ∀ i, ((L0246Cq i).toQ : ℝ) - ((L0246Lo i).toQ : ℝ) ≤ ((L0246Wq i).toQ : ℝ) := by
  intro i
  have h : (L0246Cq i).toQ - (L0246Lo i).toQ ≤ (L0246Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0246Hwhi : ∀ i, ((L0246Hi i).toQ : ℝ) - ((L0246Cq i).toQ : ℝ) ≤ ((L0246Wq i).toQ : ℝ) := by
  intro i
  have h : (L0246Hi i).toQ - (L0246Cq i).toQ ≤ (L0246Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0246Ctx : NLCtx L0246Cert :=
  mkCtx L0246Cert L0246Hlo L0246Hhi L0246Hwlo L0246Hwhi

/-- **The packed terminal accepts `L0246`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0246Term : pCheckTerm L0246W L0246Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0246TermPos : ∀ x ∈ L0246Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0246Ctx) L0246W_le L0246W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0246Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0246Shape pshapes_len)
    L0246Shape hpos hfoldPS L0246Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0246Bank {x : Fin 6 → ℝ} (hx : x ∈ L0246Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0246TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0247 -/

def L0247Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0247Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0247Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0247Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0247Cert : NLICert6 := mkRad2Cert L0247Lo L0247Hi L0247Cq L0247Wq

def L0247W : Fin 6 → PInt := rad2W L0247Cert

theorem L0247W_le : ∀ i, (L0247Cert.wq i).toQ ≤ (L0247W i).toQ := rad2W_le _

theorem L0247W_nonneg : ∀ i, 0 ≤ (L0247Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0247Wq i).toQ := by fin_cases i <;> norm_num [L0247Wq, QR.toQ]
  exact h

theorem L0247Shape : L0247Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0247Hlo : ∀ i, ((L0247Lo i).toQ : ℝ) ≤ ((L0247Cq i).toQ : ℝ) := by
  intro i
  have h : (L0247Lo i).toQ ≤ (L0247Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0247Hhi : ∀ i, ((L0247Cq i).toQ : ℝ) ≤ ((L0247Hi i).toQ : ℝ) := by
  intro i
  have h : (L0247Cq i).toQ ≤ (L0247Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0247Hwlo : ∀ i, ((L0247Cq i).toQ : ℝ) - ((L0247Lo i).toQ : ℝ) ≤ ((L0247Wq i).toQ : ℝ) := by
  intro i
  have h : (L0247Cq i).toQ - (L0247Lo i).toQ ≤ (L0247Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0247Hwhi : ∀ i, ((L0247Hi i).toQ : ℝ) - ((L0247Cq i).toQ : ℝ) ≤ ((L0247Wq i).toQ : ℝ) := by
  intro i
  have h : (L0247Hi i).toQ - (L0247Cq i).toQ ≤ (L0247Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0247Ctx : NLCtx L0247Cert :=
  mkCtx L0247Cert L0247Hlo L0247Hhi L0247Hwlo L0247Hwhi

/-- **The packed terminal accepts `L0247`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0247Term : pCheckTerm L0247W L0247Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0247TermPos : ∀ x ∈ L0247Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0247Ctx) L0247W_le L0247W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0247Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0247Shape pshapes_len)
    L0247Shape hpos hfoldPS L0247Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0247Bank {x : Fin 6 → ℝ} (hx : x ∈ L0247Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0247TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0248 -/

def L0248Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0248Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0248Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0248Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0248Cert : NLICert6 := mkRad2Cert L0248Lo L0248Hi L0248Cq L0248Wq

def L0248W : Fin 6 → PInt := rad2W L0248Cert

theorem L0248W_le : ∀ i, (L0248Cert.wq i).toQ ≤ (L0248W i).toQ := rad2W_le _

theorem L0248W_nonneg : ∀ i, 0 ≤ (L0248Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0248Wq i).toQ := by fin_cases i <;> norm_num [L0248Wq, QR.toQ]
  exact h

theorem L0248Shape : L0248Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0248Hlo : ∀ i, ((L0248Lo i).toQ : ℝ) ≤ ((L0248Cq i).toQ : ℝ) := by
  intro i
  have h : (L0248Lo i).toQ ≤ (L0248Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0248Hhi : ∀ i, ((L0248Cq i).toQ : ℝ) ≤ ((L0248Hi i).toQ : ℝ) := by
  intro i
  have h : (L0248Cq i).toQ ≤ (L0248Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0248Hwlo : ∀ i, ((L0248Cq i).toQ : ℝ) - ((L0248Lo i).toQ : ℝ) ≤ ((L0248Wq i).toQ : ℝ) := by
  intro i
  have h : (L0248Cq i).toQ - (L0248Lo i).toQ ≤ (L0248Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0248Hwhi : ∀ i, ((L0248Hi i).toQ : ℝ) - ((L0248Cq i).toQ : ℝ) ≤ ((L0248Wq i).toQ : ℝ) := by
  intro i
  have h : (L0248Hi i).toQ - (L0248Cq i).toQ ≤ (L0248Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0248Ctx : NLCtx L0248Cert :=
  mkCtx L0248Cert L0248Hlo L0248Hhi L0248Hwlo L0248Hwhi

/-- **The packed terminal accepts `L0248`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0248Term : pCheckTerm L0248W L0248Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0248TermPos : ∀ x ∈ L0248Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0248Ctx) L0248W_le L0248W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0248Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0248Shape pshapes_len)
    L0248Shape hpos hfoldPS L0248Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0248Bank {x : Fin 6 → ℝ} (hx : x ∈ L0248Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0248TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0249 -/

def L0249Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0249Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0249Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0249Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0249Cert : NLICert6 := mkRad2Cert L0249Lo L0249Hi L0249Cq L0249Wq

def L0249W : Fin 6 → PInt := rad2W L0249Cert

theorem L0249W_le : ∀ i, (L0249Cert.wq i).toQ ≤ (L0249W i).toQ := rad2W_le _

theorem L0249W_nonneg : ∀ i, 0 ≤ (L0249Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0249Wq i).toQ := by fin_cases i <;> norm_num [L0249Wq, QR.toQ]
  exact h

theorem L0249Shape : L0249Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0249Hlo : ∀ i, ((L0249Lo i).toQ : ℝ) ≤ ((L0249Cq i).toQ : ℝ) := by
  intro i
  have h : (L0249Lo i).toQ ≤ (L0249Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0249Hhi : ∀ i, ((L0249Cq i).toQ : ℝ) ≤ ((L0249Hi i).toQ : ℝ) := by
  intro i
  have h : (L0249Cq i).toQ ≤ (L0249Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0249Hwlo : ∀ i, ((L0249Cq i).toQ : ℝ) - ((L0249Lo i).toQ : ℝ) ≤ ((L0249Wq i).toQ : ℝ) := by
  intro i
  have h : (L0249Cq i).toQ - (L0249Lo i).toQ ≤ (L0249Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0249Hwhi : ∀ i, ((L0249Hi i).toQ : ℝ) - ((L0249Cq i).toQ : ℝ) ≤ ((L0249Wq i).toQ : ℝ) := by
  intro i
  have h : (L0249Hi i).toQ - (L0249Cq i).toQ ≤ (L0249Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0249Ctx : NLCtx L0249Cert :=
  mkCtx L0249Cert L0249Hlo L0249Hhi L0249Hwlo L0249Hwhi

/-- **The packed terminal accepts `L0249`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0249Term : pCheckTerm L0249W L0249Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0249TermPos : ∀ x ∈ L0249Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0249Ctx) L0249W_le L0249W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0249Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0249Shape pshapes_len)
    L0249Shape hpos hfoldPS L0249Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0249Bank {x : Fin 6 → ℝ} (hx : x ∈ L0249Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0249TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0250 -/

def L0250Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0250Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0250Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0250Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0250Cert : NLICert6 := mkRad2Cert L0250Lo L0250Hi L0250Cq L0250Wq

def L0250W : Fin 6 → PInt := rad2W L0250Cert

theorem L0250W_le : ∀ i, (L0250Cert.wq i).toQ ≤ (L0250W i).toQ := rad2W_le _

theorem L0250W_nonneg : ∀ i, 0 ≤ (L0250Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0250Wq i).toQ := by fin_cases i <;> norm_num [L0250Wq, QR.toQ]
  exact h

theorem L0250Shape : L0250Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0250Hlo : ∀ i, ((L0250Lo i).toQ : ℝ) ≤ ((L0250Cq i).toQ : ℝ) := by
  intro i
  have h : (L0250Lo i).toQ ≤ (L0250Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0250Hhi : ∀ i, ((L0250Cq i).toQ : ℝ) ≤ ((L0250Hi i).toQ : ℝ) := by
  intro i
  have h : (L0250Cq i).toQ ≤ (L0250Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0250Hwlo : ∀ i, ((L0250Cq i).toQ : ℝ) - ((L0250Lo i).toQ : ℝ) ≤ ((L0250Wq i).toQ : ℝ) := by
  intro i
  have h : (L0250Cq i).toQ - (L0250Lo i).toQ ≤ (L0250Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0250Hwhi : ∀ i, ((L0250Hi i).toQ : ℝ) - ((L0250Cq i).toQ : ℝ) ≤ ((L0250Wq i).toQ : ℝ) := by
  intro i
  have h : (L0250Hi i).toQ - (L0250Cq i).toQ ≤ (L0250Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0250Ctx : NLCtx L0250Cert :=
  mkCtx L0250Cert L0250Hlo L0250Hhi L0250Hwlo L0250Hwhi

/-- **The packed terminal accepts `L0250`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0250Term : pCheckTerm L0250W L0250Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0250TermPos : ∀ x ∈ L0250Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0250Ctx) L0250W_le L0250W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0250Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0250Shape pshapes_len)
    L0250Shape hpos hfoldPS L0250Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0250Bank {x : Fin 6 → ℝ} (hx : x ∈ L0250Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0250TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0251 -/

def L0251Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0251Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0251Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0251Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0251Cert : NLICert6 := mkRad2Cert L0251Lo L0251Hi L0251Cq L0251Wq

def L0251W : Fin 6 → PInt := rad2W L0251Cert

theorem L0251W_le : ∀ i, (L0251Cert.wq i).toQ ≤ (L0251W i).toQ := rad2W_le _

theorem L0251W_nonneg : ∀ i, 0 ≤ (L0251Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0251Wq i).toQ := by fin_cases i <;> norm_num [L0251Wq, QR.toQ]
  exact h

theorem L0251Shape : L0251Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0251Hlo : ∀ i, ((L0251Lo i).toQ : ℝ) ≤ ((L0251Cq i).toQ : ℝ) := by
  intro i
  have h : (L0251Lo i).toQ ≤ (L0251Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0251Hhi : ∀ i, ((L0251Cq i).toQ : ℝ) ≤ ((L0251Hi i).toQ : ℝ) := by
  intro i
  have h : (L0251Cq i).toQ ≤ (L0251Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0251Hwlo : ∀ i, ((L0251Cq i).toQ : ℝ) - ((L0251Lo i).toQ : ℝ) ≤ ((L0251Wq i).toQ : ℝ) := by
  intro i
  have h : (L0251Cq i).toQ - (L0251Lo i).toQ ≤ (L0251Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0251Hwhi : ∀ i, ((L0251Hi i).toQ : ℝ) - ((L0251Cq i).toQ : ℝ) ≤ ((L0251Wq i).toQ : ℝ) := by
  intro i
  have h : (L0251Hi i).toQ - (L0251Cq i).toQ ≤ (L0251Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0251Ctx : NLCtx L0251Cert :=
  mkCtx L0251Cert L0251Hlo L0251Hhi L0251Hwlo L0251Hwhi

/-- **The packed terminal accepts `L0251`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0251Term : pCheckTerm L0251W L0251Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0251TermPos : ∀ x ∈ L0251Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0251Ctx) L0251W_le L0251W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0251Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0251Shape pshapes_len)
    L0251Shape hpos hfoldPS L0251Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0251Bank {x : Fin 6 → ℝ} (hx : x ∈ L0251Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0251TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0252 -/

def L0252Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0252Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0252Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0252Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0252Cert : NLICert6 := mkRad2Cert L0252Lo L0252Hi L0252Cq L0252Wq

def L0252W : Fin 6 → PInt := rad2W L0252Cert

theorem L0252W_le : ∀ i, (L0252Cert.wq i).toQ ≤ (L0252W i).toQ := rad2W_le _

theorem L0252W_nonneg : ∀ i, 0 ≤ (L0252Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0252Wq i).toQ := by fin_cases i <;> norm_num [L0252Wq, QR.toQ]
  exact h

theorem L0252Shape : L0252Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0252Hlo : ∀ i, ((L0252Lo i).toQ : ℝ) ≤ ((L0252Cq i).toQ : ℝ) := by
  intro i
  have h : (L0252Lo i).toQ ≤ (L0252Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0252Hhi : ∀ i, ((L0252Cq i).toQ : ℝ) ≤ ((L0252Hi i).toQ : ℝ) := by
  intro i
  have h : (L0252Cq i).toQ ≤ (L0252Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0252Hwlo : ∀ i, ((L0252Cq i).toQ : ℝ) - ((L0252Lo i).toQ : ℝ) ≤ ((L0252Wq i).toQ : ℝ) := by
  intro i
  have h : (L0252Cq i).toQ - (L0252Lo i).toQ ≤ (L0252Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0252Hwhi : ∀ i, ((L0252Hi i).toQ : ℝ) - ((L0252Cq i).toQ : ℝ) ≤ ((L0252Wq i).toQ : ℝ) := by
  intro i
  have h : (L0252Hi i).toQ - (L0252Cq i).toQ ≤ (L0252Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0252Ctx : NLCtx L0252Cert :=
  mkCtx L0252Cert L0252Hlo L0252Hhi L0252Hwlo L0252Hwhi

/-- **The packed terminal accepts `L0252`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0252Term : pCheckTerm L0252W L0252Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0252TermPos : ∀ x ∈ L0252Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0252Ctx) L0252W_le L0252W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0252Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0252Shape pshapes_len)
    L0252Shape hpos hfoldPS L0252Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0252Bank {x : Fin 6 → ℝ} (hx : x ∈ L0252Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0252TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0253 -/

def L0253Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0253Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0253Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0253Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0253Cert : NLICert6 := mkRad2Cert L0253Lo L0253Hi L0253Cq L0253Wq

def L0253W : Fin 6 → PInt := rad2W L0253Cert

theorem L0253W_le : ∀ i, (L0253Cert.wq i).toQ ≤ (L0253W i).toQ := rad2W_le _

theorem L0253W_nonneg : ∀ i, 0 ≤ (L0253Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0253Wq i).toQ := by fin_cases i <;> norm_num [L0253Wq, QR.toQ]
  exact h

theorem L0253Shape : L0253Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0253Hlo : ∀ i, ((L0253Lo i).toQ : ℝ) ≤ ((L0253Cq i).toQ : ℝ) := by
  intro i
  have h : (L0253Lo i).toQ ≤ (L0253Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0253Hhi : ∀ i, ((L0253Cq i).toQ : ℝ) ≤ ((L0253Hi i).toQ : ℝ) := by
  intro i
  have h : (L0253Cq i).toQ ≤ (L0253Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0253Hwlo : ∀ i, ((L0253Cq i).toQ : ℝ) - ((L0253Lo i).toQ : ℝ) ≤ ((L0253Wq i).toQ : ℝ) := by
  intro i
  have h : (L0253Cq i).toQ - (L0253Lo i).toQ ≤ (L0253Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0253Hwhi : ∀ i, ((L0253Hi i).toQ : ℝ) - ((L0253Cq i).toQ : ℝ) ≤ ((L0253Wq i).toQ : ℝ) := by
  intro i
  have h : (L0253Hi i).toQ - (L0253Cq i).toQ ≤ (L0253Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0253Ctx : NLCtx L0253Cert :=
  mkCtx L0253Cert L0253Hlo L0253Hhi L0253Hwlo L0253Hwhi

/-- **The packed terminal accepts `L0253`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0253Term : pCheckTerm L0253W L0253Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0253TermPos : ∀ x ∈ L0253Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0253Ctx) L0253W_le L0253W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0253Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0253Shape pshapes_len)
    L0253Shape hpos hfoldPS L0253Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0253Bank {x : Fin 6 → ℝ} (hx : x ∈ L0253Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0253TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0254 -/

def L0254Lo : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0254Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0254Cq : Fin 6 → QR := ![⟨(414763 : Int), 159999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(26841051 : Int), 9999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0254Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 9999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0254Cert : NLICert6 := mkRad2Cert L0254Lo L0254Hi L0254Cq L0254Wq

def L0254W : Fin 6 → PInt := rad2W L0254Cert

theorem L0254W_le : ∀ i, (L0254Cert.wq i).toQ ≤ (L0254W i).toQ := rad2W_le _

theorem L0254W_nonneg : ∀ i, 0 ≤ (L0254Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0254Wq i).toQ := by fin_cases i <;> norm_num [L0254Wq, QR.toQ]
  exact h

theorem L0254Shape : L0254Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0254Hlo : ∀ i, ((L0254Lo i).toQ : ℝ) ≤ ((L0254Cq i).toQ : ℝ) := by
  intro i
  have h : (L0254Lo i).toQ ≤ (L0254Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0254Hhi : ∀ i, ((L0254Cq i).toQ : ℝ) ≤ ((L0254Hi i).toQ : ℝ) := by
  intro i
  have h : (L0254Cq i).toQ ≤ (L0254Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0254Hwlo : ∀ i, ((L0254Cq i).toQ : ℝ) - ((L0254Lo i).toQ : ℝ) ≤ ((L0254Wq i).toQ : ℝ) := by
  intro i
  have h : (L0254Cq i).toQ - (L0254Lo i).toQ ≤ (L0254Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0254Hwhi : ∀ i, ((L0254Hi i).toQ : ℝ) - ((L0254Cq i).toQ : ℝ) ≤ ((L0254Wq i).toQ : ℝ) := by
  intro i
  have h : (L0254Hi i).toQ - (L0254Cq i).toQ ≤ (L0254Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0254Ctx : NLCtx L0254Cert :=
  mkCtx L0254Cert L0254Hlo L0254Hhi L0254Hwlo L0254Hwhi

/-- **The packed terminal accepts `L0254`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0254Term : pCheckTerm L0254W L0254Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0254TermPos : ∀ x ∈ L0254Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0254Ctx) L0254W_le L0254W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0254Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0254Shape pshapes_len)
    L0254Shape hpos hfoldPS L0254Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0254Bank {x : Fin 6 → ℝ} (hx : x ∈ L0254Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0254TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0255 -/

def L0255Lo : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0255Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0255Cq : Fin 6 → QR := ![⟨(414763 : Int), 159999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0255Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0255Cert : NLICert6 := mkRad2Cert L0255Lo L0255Hi L0255Cq L0255Wq

def L0255W : Fin 6 → PInt := rad2W L0255Cert

theorem L0255W_le : ∀ i, (L0255Cert.wq i).toQ ≤ (L0255W i).toQ := rad2W_le _

theorem L0255W_nonneg : ∀ i, 0 ≤ (L0255Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0255Wq i).toQ := by fin_cases i <;> norm_num [L0255Wq, QR.toQ]
  exact h

theorem L0255Shape : L0255Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0255Hlo : ∀ i, ((L0255Lo i).toQ : ℝ) ≤ ((L0255Cq i).toQ : ℝ) := by
  intro i
  have h : (L0255Lo i).toQ ≤ (L0255Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0255Hhi : ∀ i, ((L0255Cq i).toQ : ℝ) ≤ ((L0255Hi i).toQ : ℝ) := by
  intro i
  have h : (L0255Cq i).toQ ≤ (L0255Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0255Hwlo : ∀ i, ((L0255Cq i).toQ : ℝ) - ((L0255Lo i).toQ : ℝ) ≤ ((L0255Wq i).toQ : ℝ) := by
  intro i
  have h : (L0255Cq i).toQ - (L0255Lo i).toQ ≤ (L0255Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0255Hwhi : ∀ i, ((L0255Hi i).toQ : ℝ) - ((L0255Cq i).toQ : ℝ) ≤ ((L0255Wq i).toQ : ℝ) := by
  intro i
  have h : (L0255Hi i).toQ - (L0255Cq i).toQ ≤ (L0255Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0255Ctx : NLCtx L0255Cert :=
  mkCtx L0255Cert L0255Hlo L0255Hhi L0255Hwlo L0255Hwhi

/-- **The packed terminal accepts `L0255`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0255Term : pCheckTerm L0255W L0255Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0255TermPos : ∀ x ∈ L0255Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0255Ctx) L0255W_le L0255W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0255Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0255Shape pshapes_len)
    L0255Shape hpos hfoldPS L0255Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0255Bank {x : Fin 6 → ℝ} (hx : x ∈ L0255Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0255TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
