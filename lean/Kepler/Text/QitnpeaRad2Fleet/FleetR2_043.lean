/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_043 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0688 -/

def L0688Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0688Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0688Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0688Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0688Cert : NLICert6 := mkRad2Cert L0688Lo L0688Hi L0688Cq L0688Wq

def L0688W : Fin 6 → PInt := rad2W L0688Cert

theorem L0688W_le : ∀ i, (L0688Cert.wq i).toQ ≤ (L0688W i).toQ := rad2W_le _

theorem L0688W_nonneg : ∀ i, 0 ≤ (L0688Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0688Wq i).toQ := by fin_cases i <;> norm_num [L0688Wq, QR.toQ]
  exact h

theorem L0688Shape : L0688Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0688Hlo : ∀ i, ((L0688Lo i).toQ : ℝ) ≤ ((L0688Cq i).toQ : ℝ) := by
  intro i
  have h : (L0688Lo i).toQ ≤ (L0688Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0688Hhi : ∀ i, ((L0688Cq i).toQ : ℝ) ≤ ((L0688Hi i).toQ : ℝ) := by
  intro i
  have h : (L0688Cq i).toQ ≤ (L0688Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0688Hwlo : ∀ i, ((L0688Cq i).toQ : ℝ) - ((L0688Lo i).toQ : ℝ) ≤ ((L0688Wq i).toQ : ℝ) := by
  intro i
  have h : (L0688Cq i).toQ - (L0688Lo i).toQ ≤ (L0688Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0688Hwhi : ∀ i, ((L0688Hi i).toQ : ℝ) - ((L0688Cq i).toQ : ℝ) ≤ ((L0688Wq i).toQ : ℝ) := by
  intro i
  have h : (L0688Hi i).toQ - (L0688Cq i).toQ ≤ (L0688Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0688Ctx : NLCtx L0688Cert :=
  mkCtx L0688Cert L0688Hlo L0688Hhi L0688Hwlo L0688Hwhi

/-- **The packed terminal accepts `L0688`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0688Term : pCheckTerm L0688W L0688Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0688TermPos : ∀ x ∈ L0688Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0688Ctx) L0688W_le L0688W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0688Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0688Shape pshapes_len)
    L0688Shape hpos hfoldPS L0688Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0688Bank {x : Fin 6 → ℝ} (hx : x ∈ L0688Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0688TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0689 -/

def L0689Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0689Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0689Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0689Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0689Cert : NLICert6 := mkRad2Cert L0689Lo L0689Hi L0689Cq L0689Wq

def L0689W : Fin 6 → PInt := rad2W L0689Cert

theorem L0689W_le : ∀ i, (L0689Cert.wq i).toQ ≤ (L0689W i).toQ := rad2W_le _

theorem L0689W_nonneg : ∀ i, 0 ≤ (L0689Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0689Wq i).toQ := by fin_cases i <;> norm_num [L0689Wq, QR.toQ]
  exact h

theorem L0689Shape : L0689Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0689Hlo : ∀ i, ((L0689Lo i).toQ : ℝ) ≤ ((L0689Cq i).toQ : ℝ) := by
  intro i
  have h : (L0689Lo i).toQ ≤ (L0689Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0689Hhi : ∀ i, ((L0689Cq i).toQ : ℝ) ≤ ((L0689Hi i).toQ : ℝ) := by
  intro i
  have h : (L0689Cq i).toQ ≤ (L0689Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0689Hwlo : ∀ i, ((L0689Cq i).toQ : ℝ) - ((L0689Lo i).toQ : ℝ) ≤ ((L0689Wq i).toQ : ℝ) := by
  intro i
  have h : (L0689Cq i).toQ - (L0689Lo i).toQ ≤ (L0689Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0689Hwhi : ∀ i, ((L0689Hi i).toQ : ℝ) - ((L0689Cq i).toQ : ℝ) ≤ ((L0689Wq i).toQ : ℝ) := by
  intro i
  have h : (L0689Hi i).toQ - (L0689Cq i).toQ ≤ (L0689Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0689Ctx : NLCtx L0689Cert :=
  mkCtx L0689Cert L0689Hlo L0689Hhi L0689Hwlo L0689Hwhi

/-- **The packed terminal accepts `L0689`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0689Term : pCheckTerm L0689W L0689Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0689TermPos : ∀ x ∈ L0689Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0689Ctx) L0689W_le L0689W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0689Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0689Shape pshapes_len)
    L0689Shape hpos hfoldPS L0689Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0689Bank {x : Fin 6 → ℝ} (hx : x ∈ L0689Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0689TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0690 -/

def L0690Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0690Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0690Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0690Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0690Cert : NLICert6 := mkRad2Cert L0690Lo L0690Hi L0690Cq L0690Wq

def L0690W : Fin 6 → PInt := rad2W L0690Cert

theorem L0690W_le : ∀ i, (L0690Cert.wq i).toQ ≤ (L0690W i).toQ := rad2W_le _

theorem L0690W_nonneg : ∀ i, 0 ≤ (L0690Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0690Wq i).toQ := by fin_cases i <;> norm_num [L0690Wq, QR.toQ]
  exact h

theorem L0690Shape : L0690Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0690Hlo : ∀ i, ((L0690Lo i).toQ : ℝ) ≤ ((L0690Cq i).toQ : ℝ) := by
  intro i
  have h : (L0690Lo i).toQ ≤ (L0690Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0690Hhi : ∀ i, ((L0690Cq i).toQ : ℝ) ≤ ((L0690Hi i).toQ : ℝ) := by
  intro i
  have h : (L0690Cq i).toQ ≤ (L0690Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0690Hwlo : ∀ i, ((L0690Cq i).toQ : ℝ) - ((L0690Lo i).toQ : ℝ) ≤ ((L0690Wq i).toQ : ℝ) := by
  intro i
  have h : (L0690Cq i).toQ - (L0690Lo i).toQ ≤ (L0690Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0690Hwhi : ∀ i, ((L0690Hi i).toQ : ℝ) - ((L0690Cq i).toQ : ℝ) ≤ ((L0690Wq i).toQ : ℝ) := by
  intro i
  have h : (L0690Hi i).toQ - (L0690Cq i).toQ ≤ (L0690Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0690Ctx : NLCtx L0690Cert :=
  mkCtx L0690Cert L0690Hlo L0690Hhi L0690Hwlo L0690Hwhi

/-- **The packed terminal accepts `L0690`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0690Term : pCheckTerm L0690W L0690Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0690TermPos : ∀ x ∈ L0690Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0690Ctx) L0690W_le L0690W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0690Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0690Shape pshapes_len)
    L0690Shape hpos hfoldPS L0690Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0690Bank {x : Fin 6 → ℝ} (hx : x ∈ L0690Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0690TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0691 -/

def L0691Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0691Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0691Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0691Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0691Cert : NLICert6 := mkRad2Cert L0691Lo L0691Hi L0691Cq L0691Wq

def L0691W : Fin 6 → PInt := rad2W L0691Cert

theorem L0691W_le : ∀ i, (L0691Cert.wq i).toQ ≤ (L0691W i).toQ := rad2W_le _

theorem L0691W_nonneg : ∀ i, 0 ≤ (L0691Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0691Wq i).toQ := by fin_cases i <;> norm_num [L0691Wq, QR.toQ]
  exact h

theorem L0691Shape : L0691Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0691Hlo : ∀ i, ((L0691Lo i).toQ : ℝ) ≤ ((L0691Cq i).toQ : ℝ) := by
  intro i
  have h : (L0691Lo i).toQ ≤ (L0691Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0691Hhi : ∀ i, ((L0691Cq i).toQ : ℝ) ≤ ((L0691Hi i).toQ : ℝ) := by
  intro i
  have h : (L0691Cq i).toQ ≤ (L0691Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0691Hwlo : ∀ i, ((L0691Cq i).toQ : ℝ) - ((L0691Lo i).toQ : ℝ) ≤ ((L0691Wq i).toQ : ℝ) := by
  intro i
  have h : (L0691Cq i).toQ - (L0691Lo i).toQ ≤ (L0691Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0691Hwhi : ∀ i, ((L0691Hi i).toQ : ℝ) - ((L0691Cq i).toQ : ℝ) ≤ ((L0691Wq i).toQ : ℝ) := by
  intro i
  have h : (L0691Hi i).toQ - (L0691Cq i).toQ ≤ (L0691Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0691Ctx : NLCtx L0691Cert :=
  mkCtx L0691Cert L0691Hlo L0691Hhi L0691Hwlo L0691Hwhi

/-- **The packed terminal accepts `L0691`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0691Term : pCheckTerm L0691W L0691Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0691TermPos : ∀ x ∈ L0691Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0691Ctx) L0691W_le L0691W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0691Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0691Shape pshapes_len)
    L0691Shape hpos hfoldPS L0691Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0691Bank {x : Fin 6 → ℝ} (hx : x ∈ L0691Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0691TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0692 -/

def L0692Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0692Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0692Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0692Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0692Cert : NLICert6 := mkRad2Cert L0692Lo L0692Hi L0692Cq L0692Wq

def L0692W : Fin 6 → PInt := rad2W L0692Cert

theorem L0692W_le : ∀ i, (L0692Cert.wq i).toQ ≤ (L0692W i).toQ := rad2W_le _

theorem L0692W_nonneg : ∀ i, 0 ≤ (L0692Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0692Wq i).toQ := by fin_cases i <;> norm_num [L0692Wq, QR.toQ]
  exact h

theorem L0692Shape : L0692Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0692Hlo : ∀ i, ((L0692Lo i).toQ : ℝ) ≤ ((L0692Cq i).toQ : ℝ) := by
  intro i
  have h : (L0692Lo i).toQ ≤ (L0692Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0692Hhi : ∀ i, ((L0692Cq i).toQ : ℝ) ≤ ((L0692Hi i).toQ : ℝ) := by
  intro i
  have h : (L0692Cq i).toQ ≤ (L0692Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0692Hwlo : ∀ i, ((L0692Cq i).toQ : ℝ) - ((L0692Lo i).toQ : ℝ) ≤ ((L0692Wq i).toQ : ℝ) := by
  intro i
  have h : (L0692Cq i).toQ - (L0692Lo i).toQ ≤ (L0692Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0692Hwhi : ∀ i, ((L0692Hi i).toQ : ℝ) - ((L0692Cq i).toQ : ℝ) ≤ ((L0692Wq i).toQ : ℝ) := by
  intro i
  have h : (L0692Hi i).toQ - (L0692Cq i).toQ ≤ (L0692Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0692Ctx : NLCtx L0692Cert :=
  mkCtx L0692Cert L0692Hlo L0692Hhi L0692Hwlo L0692Hwhi

/-- **The packed terminal accepts `L0692`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0692Term : pCheckTerm L0692W L0692Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0692TermPos : ∀ x ∈ L0692Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0692Ctx) L0692W_le L0692W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0692Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0692Shape pshapes_len)
    L0692Shape hpos hfoldPS L0692Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0692Bank {x : Fin 6 → ℝ} (hx : x ∈ L0692Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0692TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0693 -/

def L0693Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0693Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0693Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0693Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0693Cert : NLICert6 := mkRad2Cert L0693Lo L0693Hi L0693Cq L0693Wq

def L0693W : Fin 6 → PInt := rad2W L0693Cert

theorem L0693W_le : ∀ i, (L0693Cert.wq i).toQ ≤ (L0693W i).toQ := rad2W_le _

theorem L0693W_nonneg : ∀ i, 0 ≤ (L0693Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0693Wq i).toQ := by fin_cases i <;> norm_num [L0693Wq, QR.toQ]
  exact h

theorem L0693Shape : L0693Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0693Hlo : ∀ i, ((L0693Lo i).toQ : ℝ) ≤ ((L0693Cq i).toQ : ℝ) := by
  intro i
  have h : (L0693Lo i).toQ ≤ (L0693Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0693Hhi : ∀ i, ((L0693Cq i).toQ : ℝ) ≤ ((L0693Hi i).toQ : ℝ) := by
  intro i
  have h : (L0693Cq i).toQ ≤ (L0693Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0693Hwlo : ∀ i, ((L0693Cq i).toQ : ℝ) - ((L0693Lo i).toQ : ℝ) ≤ ((L0693Wq i).toQ : ℝ) := by
  intro i
  have h : (L0693Cq i).toQ - (L0693Lo i).toQ ≤ (L0693Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0693Hwhi : ∀ i, ((L0693Hi i).toQ : ℝ) - ((L0693Cq i).toQ : ℝ) ≤ ((L0693Wq i).toQ : ℝ) := by
  intro i
  have h : (L0693Hi i).toQ - (L0693Cq i).toQ ≤ (L0693Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0693Ctx : NLCtx L0693Cert :=
  mkCtx L0693Cert L0693Hlo L0693Hhi L0693Hwlo L0693Hwhi

/-- **The packed terminal accepts `L0693`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0693Term : pCheckTerm L0693W L0693Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0693TermPos : ∀ x ∈ L0693Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0693Ctx) L0693W_le L0693W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0693Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0693Shape pshapes_len)
    L0693Shape hpos hfoldPS L0693Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0693Bank {x : Fin 6 → ℝ} (hx : x ∈ L0693Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0693TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0694 -/

def L0694Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0694Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0694Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0694Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0694Cert : NLICert6 := mkRad2Cert L0694Lo L0694Hi L0694Cq L0694Wq

def L0694W : Fin 6 → PInt := rad2W L0694Cert

theorem L0694W_le : ∀ i, (L0694Cert.wq i).toQ ≤ (L0694W i).toQ := rad2W_le _

theorem L0694W_nonneg : ∀ i, 0 ≤ (L0694Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0694Wq i).toQ := by fin_cases i <;> norm_num [L0694Wq, QR.toQ]
  exact h

theorem L0694Shape : L0694Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0694Hlo : ∀ i, ((L0694Lo i).toQ : ℝ) ≤ ((L0694Cq i).toQ : ℝ) := by
  intro i
  have h : (L0694Lo i).toQ ≤ (L0694Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0694Hhi : ∀ i, ((L0694Cq i).toQ : ℝ) ≤ ((L0694Hi i).toQ : ℝ) := by
  intro i
  have h : (L0694Cq i).toQ ≤ (L0694Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0694Hwlo : ∀ i, ((L0694Cq i).toQ : ℝ) - ((L0694Lo i).toQ : ℝ) ≤ ((L0694Wq i).toQ : ℝ) := by
  intro i
  have h : (L0694Cq i).toQ - (L0694Lo i).toQ ≤ (L0694Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0694Hwhi : ∀ i, ((L0694Hi i).toQ : ℝ) - ((L0694Cq i).toQ : ℝ) ≤ ((L0694Wq i).toQ : ℝ) := by
  intro i
  have h : (L0694Hi i).toQ - (L0694Cq i).toQ ≤ (L0694Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0694Ctx : NLCtx L0694Cert :=
  mkCtx L0694Cert L0694Hlo L0694Hhi L0694Hwlo L0694Hwhi

/-- **The packed terminal accepts `L0694`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0694Term : pCheckTerm L0694W L0694Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0694TermPos : ∀ x ∈ L0694Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0694Ctx) L0694W_le L0694W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0694Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0694Shape pshapes_len)
    L0694Shape hpos hfoldPS L0694Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0694Bank {x : Fin 6 → ℝ} (hx : x ∈ L0694Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0694TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0695 -/

def L0695Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0695Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0695Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0695Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0695Cert : NLICert6 := mkRad2Cert L0695Lo L0695Hi L0695Cq L0695Wq

def L0695W : Fin 6 → PInt := rad2W L0695Cert

theorem L0695W_le : ∀ i, (L0695Cert.wq i).toQ ≤ (L0695W i).toQ := rad2W_le _

theorem L0695W_nonneg : ∀ i, 0 ≤ (L0695Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0695Wq i).toQ := by fin_cases i <;> norm_num [L0695Wq, QR.toQ]
  exact h

theorem L0695Shape : L0695Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0695Hlo : ∀ i, ((L0695Lo i).toQ : ℝ) ≤ ((L0695Cq i).toQ : ℝ) := by
  intro i
  have h : (L0695Lo i).toQ ≤ (L0695Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0695Hhi : ∀ i, ((L0695Cq i).toQ : ℝ) ≤ ((L0695Hi i).toQ : ℝ) := by
  intro i
  have h : (L0695Cq i).toQ ≤ (L0695Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0695Hwlo : ∀ i, ((L0695Cq i).toQ : ℝ) - ((L0695Lo i).toQ : ℝ) ≤ ((L0695Wq i).toQ : ℝ) := by
  intro i
  have h : (L0695Cq i).toQ - (L0695Lo i).toQ ≤ (L0695Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0695Hwhi : ∀ i, ((L0695Hi i).toQ : ℝ) - ((L0695Cq i).toQ : ℝ) ≤ ((L0695Wq i).toQ : ℝ) := by
  intro i
  have h : (L0695Hi i).toQ - (L0695Cq i).toQ ≤ (L0695Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0695Ctx : NLCtx L0695Cert :=
  mkCtx L0695Cert L0695Hlo L0695Hhi L0695Hwlo L0695Hwhi

/-- **The packed terminal accepts `L0695`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0695Term : pCheckTerm L0695W L0695Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0695TermPos : ∀ x ∈ L0695Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0695Ctx) L0695W_le L0695W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0695Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0695Shape pshapes_len)
    L0695Shape hpos hfoldPS L0695Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0695Bank {x : Fin 6 → ℝ} (hx : x ∈ L0695Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0695TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0696 -/

def L0696Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0696Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0696Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0696Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0696Cert : NLICert6 := mkRad2Cert L0696Lo L0696Hi L0696Cq L0696Wq

def L0696W : Fin 6 → PInt := rad2W L0696Cert

theorem L0696W_le : ∀ i, (L0696Cert.wq i).toQ ≤ (L0696W i).toQ := rad2W_le _

theorem L0696W_nonneg : ∀ i, 0 ≤ (L0696Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0696Wq i).toQ := by fin_cases i <;> norm_num [L0696Wq, QR.toQ]
  exact h

theorem L0696Shape : L0696Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0696Hlo : ∀ i, ((L0696Lo i).toQ : ℝ) ≤ ((L0696Cq i).toQ : ℝ) := by
  intro i
  have h : (L0696Lo i).toQ ≤ (L0696Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0696Hhi : ∀ i, ((L0696Cq i).toQ : ℝ) ≤ ((L0696Hi i).toQ : ℝ) := by
  intro i
  have h : (L0696Cq i).toQ ≤ (L0696Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0696Hwlo : ∀ i, ((L0696Cq i).toQ : ℝ) - ((L0696Lo i).toQ : ℝ) ≤ ((L0696Wq i).toQ : ℝ) := by
  intro i
  have h : (L0696Cq i).toQ - (L0696Lo i).toQ ≤ (L0696Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0696Hwhi : ∀ i, ((L0696Hi i).toQ : ℝ) - ((L0696Cq i).toQ : ℝ) ≤ ((L0696Wq i).toQ : ℝ) := by
  intro i
  have h : (L0696Hi i).toQ - (L0696Cq i).toQ ≤ (L0696Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0696Ctx : NLCtx L0696Cert :=
  mkCtx L0696Cert L0696Hlo L0696Hhi L0696Hwlo L0696Hwhi

/-- **The packed terminal accepts `L0696`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0696Term : pCheckTerm L0696W L0696Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0696TermPos : ∀ x ∈ L0696Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0696Ctx) L0696W_le L0696W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0696Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0696Shape pshapes_len)
    L0696Shape hpos hfoldPS L0696Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0696Bank {x : Fin 6 → ℝ} (hx : x ∈ L0696Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0696TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0697 -/

def L0697Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0697Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0697Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0697Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0697Cert : NLICert6 := mkRad2Cert L0697Lo L0697Hi L0697Cq L0697Wq

def L0697W : Fin 6 → PInt := rad2W L0697Cert

theorem L0697W_le : ∀ i, (L0697Cert.wq i).toQ ≤ (L0697W i).toQ := rad2W_le _

theorem L0697W_nonneg : ∀ i, 0 ≤ (L0697Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0697Wq i).toQ := by fin_cases i <;> norm_num [L0697Wq, QR.toQ]
  exact h

theorem L0697Shape : L0697Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0697Hlo : ∀ i, ((L0697Lo i).toQ : ℝ) ≤ ((L0697Cq i).toQ : ℝ) := by
  intro i
  have h : (L0697Lo i).toQ ≤ (L0697Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0697Hhi : ∀ i, ((L0697Cq i).toQ : ℝ) ≤ ((L0697Hi i).toQ : ℝ) := by
  intro i
  have h : (L0697Cq i).toQ ≤ (L0697Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0697Hwlo : ∀ i, ((L0697Cq i).toQ : ℝ) - ((L0697Lo i).toQ : ℝ) ≤ ((L0697Wq i).toQ : ℝ) := by
  intro i
  have h : (L0697Cq i).toQ - (L0697Lo i).toQ ≤ (L0697Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0697Hwhi : ∀ i, ((L0697Hi i).toQ : ℝ) - ((L0697Cq i).toQ : ℝ) ≤ ((L0697Wq i).toQ : ℝ) := by
  intro i
  have h : (L0697Hi i).toQ - (L0697Cq i).toQ ≤ (L0697Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0697Ctx : NLCtx L0697Cert :=
  mkCtx L0697Cert L0697Hlo L0697Hhi L0697Hwlo L0697Hwhi

/-- **The packed terminal accepts `L0697`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0697Term : pCheckTerm L0697W L0697Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0697TermPos : ∀ x ∈ L0697Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0697Ctx) L0697W_le L0697W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0697Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0697Shape pshapes_len)
    L0697Shape hpos hfoldPS L0697Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0697Bank {x : Fin 6 → ℝ} (hx : x ∈ L0697Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0697TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0698 -/

def L0698Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0698Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0698Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0698Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0698Cert : NLICert6 := mkRad2Cert L0698Lo L0698Hi L0698Cq L0698Wq

def L0698W : Fin 6 → PInt := rad2W L0698Cert

theorem L0698W_le : ∀ i, (L0698Cert.wq i).toQ ≤ (L0698W i).toQ := rad2W_le _

theorem L0698W_nonneg : ∀ i, 0 ≤ (L0698Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0698Wq i).toQ := by fin_cases i <;> norm_num [L0698Wq, QR.toQ]
  exact h

theorem L0698Shape : L0698Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0698Hlo : ∀ i, ((L0698Lo i).toQ : ℝ) ≤ ((L0698Cq i).toQ : ℝ) := by
  intro i
  have h : (L0698Lo i).toQ ≤ (L0698Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0698Hhi : ∀ i, ((L0698Cq i).toQ : ℝ) ≤ ((L0698Hi i).toQ : ℝ) := by
  intro i
  have h : (L0698Cq i).toQ ≤ (L0698Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0698Hwlo : ∀ i, ((L0698Cq i).toQ : ℝ) - ((L0698Lo i).toQ : ℝ) ≤ ((L0698Wq i).toQ : ℝ) := by
  intro i
  have h : (L0698Cq i).toQ - (L0698Lo i).toQ ≤ (L0698Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0698Hwhi : ∀ i, ((L0698Hi i).toQ : ℝ) - ((L0698Cq i).toQ : ℝ) ≤ ((L0698Wq i).toQ : ℝ) := by
  intro i
  have h : (L0698Hi i).toQ - (L0698Cq i).toQ ≤ (L0698Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0698Ctx : NLCtx L0698Cert :=
  mkCtx L0698Cert L0698Hlo L0698Hhi L0698Hwlo L0698Hwhi

/-- **The packed terminal accepts `L0698`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0698Term : pCheckTerm L0698W L0698Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0698TermPos : ∀ x ∈ L0698Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0698Ctx) L0698W_le L0698W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0698Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0698Shape pshapes_len)
    L0698Shape hpos hfoldPS L0698Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0698Bank {x : Fin 6 → ℝ} (hx : x ∈ L0698Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0698TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0699 -/

def L0699Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0699Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0699Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0699Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0699Cert : NLICert6 := mkRad2Cert L0699Lo L0699Hi L0699Cq L0699Wq

def L0699W : Fin 6 → PInt := rad2W L0699Cert

theorem L0699W_le : ∀ i, (L0699Cert.wq i).toQ ≤ (L0699W i).toQ := rad2W_le _

theorem L0699W_nonneg : ∀ i, 0 ≤ (L0699Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0699Wq i).toQ := by fin_cases i <;> norm_num [L0699Wq, QR.toQ]
  exact h

theorem L0699Shape : L0699Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0699Hlo : ∀ i, ((L0699Lo i).toQ : ℝ) ≤ ((L0699Cq i).toQ : ℝ) := by
  intro i
  have h : (L0699Lo i).toQ ≤ (L0699Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0699Hhi : ∀ i, ((L0699Cq i).toQ : ℝ) ≤ ((L0699Hi i).toQ : ℝ) := by
  intro i
  have h : (L0699Cq i).toQ ≤ (L0699Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0699Hwlo : ∀ i, ((L0699Cq i).toQ : ℝ) - ((L0699Lo i).toQ : ℝ) ≤ ((L0699Wq i).toQ : ℝ) := by
  intro i
  have h : (L0699Cq i).toQ - (L0699Lo i).toQ ≤ (L0699Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0699Hwhi : ∀ i, ((L0699Hi i).toQ : ℝ) - ((L0699Cq i).toQ : ℝ) ≤ ((L0699Wq i).toQ : ℝ) := by
  intro i
  have h : (L0699Hi i).toQ - (L0699Cq i).toQ ≤ (L0699Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0699Ctx : NLCtx L0699Cert :=
  mkCtx L0699Cert L0699Hlo L0699Hhi L0699Hwlo L0699Hwhi

/-- **The packed terminal accepts `L0699`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0699Term : pCheckTerm L0699W L0699Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0699TermPos : ∀ x ∈ L0699Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0699Ctx) L0699W_le L0699W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0699Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0699Shape pshapes_len)
    L0699Shape hpos hfoldPS L0699Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0699Bank {x : Fin 6 → ℝ} (hx : x ∈ L0699Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0699TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0700 -/

def L0700Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0700Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0700Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0700Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0700Cert : NLICert6 := mkRad2Cert L0700Lo L0700Hi L0700Cq L0700Wq

def L0700W : Fin 6 → PInt := rad2W L0700Cert

theorem L0700W_le : ∀ i, (L0700Cert.wq i).toQ ≤ (L0700W i).toQ := rad2W_le _

theorem L0700W_nonneg : ∀ i, 0 ≤ (L0700Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0700Wq i).toQ := by fin_cases i <;> norm_num [L0700Wq, QR.toQ]
  exact h

theorem L0700Shape : L0700Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0700Hlo : ∀ i, ((L0700Lo i).toQ : ℝ) ≤ ((L0700Cq i).toQ : ℝ) := by
  intro i
  have h : (L0700Lo i).toQ ≤ (L0700Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0700Hhi : ∀ i, ((L0700Cq i).toQ : ℝ) ≤ ((L0700Hi i).toQ : ℝ) := by
  intro i
  have h : (L0700Cq i).toQ ≤ (L0700Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0700Hwlo : ∀ i, ((L0700Cq i).toQ : ℝ) - ((L0700Lo i).toQ : ℝ) ≤ ((L0700Wq i).toQ : ℝ) := by
  intro i
  have h : (L0700Cq i).toQ - (L0700Lo i).toQ ≤ (L0700Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0700Hwhi : ∀ i, ((L0700Hi i).toQ : ℝ) - ((L0700Cq i).toQ : ℝ) ≤ ((L0700Wq i).toQ : ℝ) := by
  intro i
  have h : (L0700Hi i).toQ - (L0700Cq i).toQ ≤ (L0700Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0700Ctx : NLCtx L0700Cert :=
  mkCtx L0700Cert L0700Hlo L0700Hhi L0700Hwlo L0700Hwhi

/-- **The packed terminal accepts `L0700`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0700Term : pCheckTerm L0700W L0700Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0700TermPos : ∀ x ∈ L0700Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0700Ctx) L0700W_le L0700W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0700Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0700Shape pshapes_len)
    L0700Shape hpos hfoldPS L0700Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0700Bank {x : Fin 6 → ℝ} (hx : x ∈ L0700Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0700TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0701 -/

def L0701Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0701Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0701Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0701Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0701Cert : NLICert6 := mkRad2Cert L0701Lo L0701Hi L0701Cq L0701Wq

def L0701W : Fin 6 → PInt := rad2W L0701Cert

theorem L0701W_le : ∀ i, (L0701Cert.wq i).toQ ≤ (L0701W i).toQ := rad2W_le _

theorem L0701W_nonneg : ∀ i, 0 ≤ (L0701Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0701Wq i).toQ := by fin_cases i <;> norm_num [L0701Wq, QR.toQ]
  exact h

theorem L0701Shape : L0701Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0701Hlo : ∀ i, ((L0701Lo i).toQ : ℝ) ≤ ((L0701Cq i).toQ : ℝ) := by
  intro i
  have h : (L0701Lo i).toQ ≤ (L0701Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0701Hhi : ∀ i, ((L0701Cq i).toQ : ℝ) ≤ ((L0701Hi i).toQ : ℝ) := by
  intro i
  have h : (L0701Cq i).toQ ≤ (L0701Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0701Hwlo : ∀ i, ((L0701Cq i).toQ : ℝ) - ((L0701Lo i).toQ : ℝ) ≤ ((L0701Wq i).toQ : ℝ) := by
  intro i
  have h : (L0701Cq i).toQ - (L0701Lo i).toQ ≤ (L0701Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0701Hwhi : ∀ i, ((L0701Hi i).toQ : ℝ) - ((L0701Cq i).toQ : ℝ) ≤ ((L0701Wq i).toQ : ℝ) := by
  intro i
  have h : (L0701Hi i).toQ - (L0701Cq i).toQ ≤ (L0701Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0701Ctx : NLCtx L0701Cert :=
  mkCtx L0701Cert L0701Hlo L0701Hhi L0701Hwlo L0701Hwhi

/-- **The packed terminal accepts `L0701`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0701Term : pCheckTerm L0701W L0701Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0701TermPos : ∀ x ∈ L0701Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0701Ctx) L0701W_le L0701W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0701Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0701Shape pshapes_len)
    L0701Shape hpos hfoldPS L0701Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0701Bank {x : Fin 6 → ℝ} (hx : x ∈ L0701Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0701TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0702 -/

def L0702Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0702Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0702Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0702Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0702Cert : NLICert6 := mkRad2Cert L0702Lo L0702Hi L0702Cq L0702Wq

def L0702W : Fin 6 → PInt := rad2W L0702Cert

theorem L0702W_le : ∀ i, (L0702Cert.wq i).toQ ≤ (L0702W i).toQ := rad2W_le _

theorem L0702W_nonneg : ∀ i, 0 ≤ (L0702Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0702Wq i).toQ := by fin_cases i <;> norm_num [L0702Wq, QR.toQ]
  exact h

theorem L0702Shape : L0702Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0702Hlo : ∀ i, ((L0702Lo i).toQ : ℝ) ≤ ((L0702Cq i).toQ : ℝ) := by
  intro i
  have h : (L0702Lo i).toQ ≤ (L0702Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0702Hhi : ∀ i, ((L0702Cq i).toQ : ℝ) ≤ ((L0702Hi i).toQ : ℝ) := by
  intro i
  have h : (L0702Cq i).toQ ≤ (L0702Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0702Hwlo : ∀ i, ((L0702Cq i).toQ : ℝ) - ((L0702Lo i).toQ : ℝ) ≤ ((L0702Wq i).toQ : ℝ) := by
  intro i
  have h : (L0702Cq i).toQ - (L0702Lo i).toQ ≤ (L0702Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0702Hwhi : ∀ i, ((L0702Hi i).toQ : ℝ) - ((L0702Cq i).toQ : ℝ) ≤ ((L0702Wq i).toQ : ℝ) := by
  intro i
  have h : (L0702Hi i).toQ - (L0702Cq i).toQ ≤ (L0702Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0702Ctx : NLCtx L0702Cert :=
  mkCtx L0702Cert L0702Hlo L0702Hhi L0702Hwlo L0702Hwhi

/-- **The packed terminal accepts `L0702`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0702Term : pCheckTerm L0702W L0702Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0702TermPos : ∀ x ∈ L0702Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0702Ctx) L0702W_le L0702W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0702Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0702Shape pshapes_len)
    L0702Shape hpos hfoldPS L0702Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0702Bank {x : Fin 6 → ℝ} (hx : x ∈ L0702Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0702TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0703 -/

def L0703Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0703Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0703Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0703Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0703Cert : NLICert6 := mkRad2Cert L0703Lo L0703Hi L0703Cq L0703Wq

def L0703W : Fin 6 → PInt := rad2W L0703Cert

theorem L0703W_le : ∀ i, (L0703Cert.wq i).toQ ≤ (L0703W i).toQ := rad2W_le _

theorem L0703W_nonneg : ∀ i, 0 ≤ (L0703Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0703Wq i).toQ := by fin_cases i <;> norm_num [L0703Wq, QR.toQ]
  exact h

theorem L0703Shape : L0703Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0703Hlo : ∀ i, ((L0703Lo i).toQ : ℝ) ≤ ((L0703Cq i).toQ : ℝ) := by
  intro i
  have h : (L0703Lo i).toQ ≤ (L0703Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0703Hhi : ∀ i, ((L0703Cq i).toQ : ℝ) ≤ ((L0703Hi i).toQ : ℝ) := by
  intro i
  have h : (L0703Cq i).toQ ≤ (L0703Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0703Hwlo : ∀ i, ((L0703Cq i).toQ : ℝ) - ((L0703Lo i).toQ : ℝ) ≤ ((L0703Wq i).toQ : ℝ) := by
  intro i
  have h : (L0703Cq i).toQ - (L0703Lo i).toQ ≤ (L0703Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0703Hwhi : ∀ i, ((L0703Hi i).toQ : ℝ) - ((L0703Cq i).toQ : ℝ) ≤ ((L0703Wq i).toQ : ℝ) := by
  intro i
  have h : (L0703Hi i).toQ - (L0703Cq i).toQ ≤ (L0703Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0703Ctx : NLCtx L0703Cert :=
  mkCtx L0703Cert L0703Hlo L0703Hhi L0703Hwlo L0703Hwhi

/-- **The packed terminal accepts `L0703`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0703Term : pCheckTerm L0703W L0703Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0703TermPos : ∀ x ∈ L0703Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0703Ctx) L0703W_le L0703W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0703Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0703Shape pshapes_len)
    L0703Shape hpos hfoldPS L0703Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0703Bank {x : Fin 6 → ℝ} (hx : x ∈ L0703Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0703TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
