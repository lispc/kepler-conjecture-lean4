/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_031 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0496 -/

def L0496Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0496Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0496Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0496Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0496Cert : NLICert6 := mkRad2Cert L0496Lo L0496Hi L0496Cq L0496Wq

def L0496W : Fin 6 → PInt := rad2W L0496Cert

theorem L0496W_le : ∀ i, (L0496Cert.wq i).toQ ≤ (L0496W i).toQ := rad2W_le _

theorem L0496W_nonneg : ∀ i, 0 ≤ (L0496Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0496Wq i).toQ := by fin_cases i <;> norm_num [L0496Wq, QR.toQ]
  exact h

theorem L0496Shape : L0496Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0496Hlo : ∀ i, ((L0496Lo i).toQ : ℝ) ≤ ((L0496Cq i).toQ : ℝ) := by
  intro i
  have h : (L0496Lo i).toQ ≤ (L0496Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0496Hhi : ∀ i, ((L0496Cq i).toQ : ℝ) ≤ ((L0496Hi i).toQ : ℝ) := by
  intro i
  have h : (L0496Cq i).toQ ≤ (L0496Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0496Hwlo : ∀ i, ((L0496Cq i).toQ : ℝ) - ((L0496Lo i).toQ : ℝ) ≤ ((L0496Wq i).toQ : ℝ) := by
  intro i
  have h : (L0496Cq i).toQ - (L0496Lo i).toQ ≤ (L0496Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0496Hwhi : ∀ i, ((L0496Hi i).toQ : ℝ) - ((L0496Cq i).toQ : ℝ) ≤ ((L0496Wq i).toQ : ℝ) := by
  intro i
  have h : (L0496Hi i).toQ - (L0496Cq i).toQ ≤ (L0496Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0496Ctx : NLCtx L0496Cert :=
  mkCtx L0496Cert L0496Hlo L0496Hhi L0496Hwlo L0496Hwhi

/-- **The packed terminal accepts `L0496`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0496Term : pCheckTerm L0496W L0496Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0496TermPos : ∀ x ∈ L0496Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0496Ctx) L0496W_le L0496W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0496Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0496Shape pshapes_len)
    L0496Shape hpos hfoldPS L0496Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0496Bank {x : Fin 6 → ℝ} (hx : x ∈ L0496Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0496TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0497 -/

def L0497Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0497Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0497Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0497Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0497Cert : NLICert6 := mkRad2Cert L0497Lo L0497Hi L0497Cq L0497Wq

def L0497W : Fin 6 → PInt := rad2W L0497Cert

theorem L0497W_le : ∀ i, (L0497Cert.wq i).toQ ≤ (L0497W i).toQ := rad2W_le _

theorem L0497W_nonneg : ∀ i, 0 ≤ (L0497Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0497Wq i).toQ := by fin_cases i <;> norm_num [L0497Wq, QR.toQ]
  exact h

theorem L0497Shape : L0497Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0497Hlo : ∀ i, ((L0497Lo i).toQ : ℝ) ≤ ((L0497Cq i).toQ : ℝ) := by
  intro i
  have h : (L0497Lo i).toQ ≤ (L0497Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0497Hhi : ∀ i, ((L0497Cq i).toQ : ℝ) ≤ ((L0497Hi i).toQ : ℝ) := by
  intro i
  have h : (L0497Cq i).toQ ≤ (L0497Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0497Hwlo : ∀ i, ((L0497Cq i).toQ : ℝ) - ((L0497Lo i).toQ : ℝ) ≤ ((L0497Wq i).toQ : ℝ) := by
  intro i
  have h : (L0497Cq i).toQ - (L0497Lo i).toQ ≤ (L0497Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0497Hwhi : ∀ i, ((L0497Hi i).toQ : ℝ) - ((L0497Cq i).toQ : ℝ) ≤ ((L0497Wq i).toQ : ℝ) := by
  intro i
  have h : (L0497Hi i).toQ - (L0497Cq i).toQ ≤ (L0497Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0497Ctx : NLCtx L0497Cert :=
  mkCtx L0497Cert L0497Hlo L0497Hhi L0497Hwlo L0497Hwhi

/-- **The packed terminal accepts `L0497`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0497Term : pCheckTerm L0497W L0497Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0497TermPos : ∀ x ∈ L0497Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0497Ctx) L0497W_le L0497W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0497Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0497Shape pshapes_len)
    L0497Shape hpos hfoldPS L0497Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0497Bank {x : Fin 6 → ℝ} (hx : x ∈ L0497Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0497TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0498 -/

def L0498Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0498Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0498Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0498Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0498Cert : NLICert6 := mkRad2Cert L0498Lo L0498Hi L0498Cq L0498Wq

def L0498W : Fin 6 → PInt := rad2W L0498Cert

theorem L0498W_le : ∀ i, (L0498Cert.wq i).toQ ≤ (L0498W i).toQ := rad2W_le _

theorem L0498W_nonneg : ∀ i, 0 ≤ (L0498Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0498Wq i).toQ := by fin_cases i <;> norm_num [L0498Wq, QR.toQ]
  exact h

theorem L0498Shape : L0498Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0498Hlo : ∀ i, ((L0498Lo i).toQ : ℝ) ≤ ((L0498Cq i).toQ : ℝ) := by
  intro i
  have h : (L0498Lo i).toQ ≤ (L0498Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0498Hhi : ∀ i, ((L0498Cq i).toQ : ℝ) ≤ ((L0498Hi i).toQ : ℝ) := by
  intro i
  have h : (L0498Cq i).toQ ≤ (L0498Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0498Hwlo : ∀ i, ((L0498Cq i).toQ : ℝ) - ((L0498Lo i).toQ : ℝ) ≤ ((L0498Wq i).toQ : ℝ) := by
  intro i
  have h : (L0498Cq i).toQ - (L0498Lo i).toQ ≤ (L0498Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0498Hwhi : ∀ i, ((L0498Hi i).toQ : ℝ) - ((L0498Cq i).toQ : ℝ) ≤ ((L0498Wq i).toQ : ℝ) := by
  intro i
  have h : (L0498Hi i).toQ - (L0498Cq i).toQ ≤ (L0498Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0498Ctx : NLCtx L0498Cert :=
  mkCtx L0498Cert L0498Hlo L0498Hhi L0498Hwlo L0498Hwhi

/-- **The packed terminal accepts `L0498`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0498Term : pCheckTerm L0498W L0498Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0498TermPos : ∀ x ∈ L0498Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0498Ctx) L0498W_le L0498W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0498Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0498Shape pshapes_len)
    L0498Shape hpos hfoldPS L0498Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0498Bank {x : Fin 6 → ℝ} (hx : x ∈ L0498Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0498TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0499 -/

def L0499Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0499Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0499Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0499Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0499Cert : NLICert6 := mkRad2Cert L0499Lo L0499Hi L0499Cq L0499Wq

def L0499W : Fin 6 → PInt := rad2W L0499Cert

theorem L0499W_le : ∀ i, (L0499Cert.wq i).toQ ≤ (L0499W i).toQ := rad2W_le _

theorem L0499W_nonneg : ∀ i, 0 ≤ (L0499Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0499Wq i).toQ := by fin_cases i <;> norm_num [L0499Wq, QR.toQ]
  exact h

theorem L0499Shape : L0499Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0499Hlo : ∀ i, ((L0499Lo i).toQ : ℝ) ≤ ((L0499Cq i).toQ : ℝ) := by
  intro i
  have h : (L0499Lo i).toQ ≤ (L0499Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0499Hhi : ∀ i, ((L0499Cq i).toQ : ℝ) ≤ ((L0499Hi i).toQ : ℝ) := by
  intro i
  have h : (L0499Cq i).toQ ≤ (L0499Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0499Hwlo : ∀ i, ((L0499Cq i).toQ : ℝ) - ((L0499Lo i).toQ : ℝ) ≤ ((L0499Wq i).toQ : ℝ) := by
  intro i
  have h : (L0499Cq i).toQ - (L0499Lo i).toQ ≤ (L0499Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0499Hwhi : ∀ i, ((L0499Hi i).toQ : ℝ) - ((L0499Cq i).toQ : ℝ) ≤ ((L0499Wq i).toQ : ℝ) := by
  intro i
  have h : (L0499Hi i).toQ - (L0499Cq i).toQ ≤ (L0499Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0499Ctx : NLCtx L0499Cert :=
  mkCtx L0499Cert L0499Hlo L0499Hhi L0499Hwlo L0499Hwhi

/-- **The packed terminal accepts `L0499`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0499Term : pCheckTerm L0499W L0499Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0499TermPos : ∀ x ∈ L0499Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0499Ctx) L0499W_le L0499W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0499Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0499Shape pshapes_len)
    L0499Shape hpos hfoldPS L0499Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0499Bank {x : Fin 6 → ℝ} (hx : x ∈ L0499Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0499TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0500 -/

def L0500Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0500Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0500Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0500Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0500Cert : NLICert6 := mkRad2Cert L0500Lo L0500Hi L0500Cq L0500Wq

def L0500W : Fin 6 → PInt := rad2W L0500Cert

theorem L0500W_le : ∀ i, (L0500Cert.wq i).toQ ≤ (L0500W i).toQ := rad2W_le _

theorem L0500W_nonneg : ∀ i, 0 ≤ (L0500Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0500Wq i).toQ := by fin_cases i <;> norm_num [L0500Wq, QR.toQ]
  exact h

theorem L0500Shape : L0500Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0500Hlo : ∀ i, ((L0500Lo i).toQ : ℝ) ≤ ((L0500Cq i).toQ : ℝ) := by
  intro i
  have h : (L0500Lo i).toQ ≤ (L0500Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0500Hhi : ∀ i, ((L0500Cq i).toQ : ℝ) ≤ ((L0500Hi i).toQ : ℝ) := by
  intro i
  have h : (L0500Cq i).toQ ≤ (L0500Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0500Hwlo : ∀ i, ((L0500Cq i).toQ : ℝ) - ((L0500Lo i).toQ : ℝ) ≤ ((L0500Wq i).toQ : ℝ) := by
  intro i
  have h : (L0500Cq i).toQ - (L0500Lo i).toQ ≤ (L0500Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0500Hwhi : ∀ i, ((L0500Hi i).toQ : ℝ) - ((L0500Cq i).toQ : ℝ) ≤ ((L0500Wq i).toQ : ℝ) := by
  intro i
  have h : (L0500Hi i).toQ - (L0500Cq i).toQ ≤ (L0500Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0500Ctx : NLCtx L0500Cert :=
  mkCtx L0500Cert L0500Hlo L0500Hhi L0500Hwlo L0500Hwhi

/-- **The packed terminal accepts `L0500`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0500Term : pCheckTerm L0500W L0500Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0500TermPos : ∀ x ∈ L0500Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0500Ctx) L0500W_le L0500W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0500Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0500Shape pshapes_len)
    L0500Shape hpos hfoldPS L0500Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0500Bank {x : Fin 6 → ℝ} (hx : x ∈ L0500Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0500TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0501 -/

def L0501Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0501Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0501Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0501Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0501Cert : NLICert6 := mkRad2Cert L0501Lo L0501Hi L0501Cq L0501Wq

def L0501W : Fin 6 → PInt := rad2W L0501Cert

theorem L0501W_le : ∀ i, (L0501Cert.wq i).toQ ≤ (L0501W i).toQ := rad2W_le _

theorem L0501W_nonneg : ∀ i, 0 ≤ (L0501Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0501Wq i).toQ := by fin_cases i <;> norm_num [L0501Wq, QR.toQ]
  exact h

theorem L0501Shape : L0501Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0501Hlo : ∀ i, ((L0501Lo i).toQ : ℝ) ≤ ((L0501Cq i).toQ : ℝ) := by
  intro i
  have h : (L0501Lo i).toQ ≤ (L0501Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0501Hhi : ∀ i, ((L0501Cq i).toQ : ℝ) ≤ ((L0501Hi i).toQ : ℝ) := by
  intro i
  have h : (L0501Cq i).toQ ≤ (L0501Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0501Hwlo : ∀ i, ((L0501Cq i).toQ : ℝ) - ((L0501Lo i).toQ : ℝ) ≤ ((L0501Wq i).toQ : ℝ) := by
  intro i
  have h : (L0501Cq i).toQ - (L0501Lo i).toQ ≤ (L0501Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0501Hwhi : ∀ i, ((L0501Hi i).toQ : ℝ) - ((L0501Cq i).toQ : ℝ) ≤ ((L0501Wq i).toQ : ℝ) := by
  intro i
  have h : (L0501Hi i).toQ - (L0501Cq i).toQ ≤ (L0501Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0501Ctx : NLCtx L0501Cert :=
  mkCtx L0501Cert L0501Hlo L0501Hhi L0501Hwlo L0501Hwhi

/-- **The packed terminal accepts `L0501`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0501Term : pCheckTerm L0501W L0501Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0501TermPos : ∀ x ∈ L0501Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0501Ctx) L0501W_le L0501W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0501Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0501Shape pshapes_len)
    L0501Shape hpos hfoldPS L0501Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0501Bank {x : Fin 6 → ℝ} (hx : x ∈ L0501Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0501TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0502 -/

def L0502Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0502Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0502Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0502Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0502Cert : NLICert6 := mkRad2Cert L0502Lo L0502Hi L0502Cq L0502Wq

def L0502W : Fin 6 → PInt := rad2W L0502Cert

theorem L0502W_le : ∀ i, (L0502Cert.wq i).toQ ≤ (L0502W i).toQ := rad2W_le _

theorem L0502W_nonneg : ∀ i, 0 ≤ (L0502Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0502Wq i).toQ := by fin_cases i <;> norm_num [L0502Wq, QR.toQ]
  exact h

theorem L0502Shape : L0502Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0502Hlo : ∀ i, ((L0502Lo i).toQ : ℝ) ≤ ((L0502Cq i).toQ : ℝ) := by
  intro i
  have h : (L0502Lo i).toQ ≤ (L0502Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0502Hhi : ∀ i, ((L0502Cq i).toQ : ℝ) ≤ ((L0502Hi i).toQ : ℝ) := by
  intro i
  have h : (L0502Cq i).toQ ≤ (L0502Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0502Hwlo : ∀ i, ((L0502Cq i).toQ : ℝ) - ((L0502Lo i).toQ : ℝ) ≤ ((L0502Wq i).toQ : ℝ) := by
  intro i
  have h : (L0502Cq i).toQ - (L0502Lo i).toQ ≤ (L0502Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0502Hwhi : ∀ i, ((L0502Hi i).toQ : ℝ) - ((L0502Cq i).toQ : ℝ) ≤ ((L0502Wq i).toQ : ℝ) := by
  intro i
  have h : (L0502Hi i).toQ - (L0502Cq i).toQ ≤ (L0502Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0502Ctx : NLCtx L0502Cert :=
  mkCtx L0502Cert L0502Hlo L0502Hhi L0502Hwlo L0502Hwhi

/-- **The packed terminal accepts `L0502`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0502Term : pCheckTerm L0502W L0502Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0502TermPos : ∀ x ∈ L0502Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0502Ctx) L0502W_le L0502W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0502Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0502Shape pshapes_len)
    L0502Shape hpos hfoldPS L0502Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0502Bank {x : Fin 6 → ℝ} (hx : x ∈ L0502Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0502TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0503 -/

def L0503Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0503Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0503Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0503Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0503Cert : NLICert6 := mkRad2Cert L0503Lo L0503Hi L0503Cq L0503Wq

def L0503W : Fin 6 → PInt := rad2W L0503Cert

theorem L0503W_le : ∀ i, (L0503Cert.wq i).toQ ≤ (L0503W i).toQ := rad2W_le _

theorem L0503W_nonneg : ∀ i, 0 ≤ (L0503Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0503Wq i).toQ := by fin_cases i <;> norm_num [L0503Wq, QR.toQ]
  exact h

theorem L0503Shape : L0503Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0503Hlo : ∀ i, ((L0503Lo i).toQ : ℝ) ≤ ((L0503Cq i).toQ : ℝ) := by
  intro i
  have h : (L0503Lo i).toQ ≤ (L0503Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0503Hhi : ∀ i, ((L0503Cq i).toQ : ℝ) ≤ ((L0503Hi i).toQ : ℝ) := by
  intro i
  have h : (L0503Cq i).toQ ≤ (L0503Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0503Hwlo : ∀ i, ((L0503Cq i).toQ : ℝ) - ((L0503Lo i).toQ : ℝ) ≤ ((L0503Wq i).toQ : ℝ) := by
  intro i
  have h : (L0503Cq i).toQ - (L0503Lo i).toQ ≤ (L0503Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0503Hwhi : ∀ i, ((L0503Hi i).toQ : ℝ) - ((L0503Cq i).toQ : ℝ) ≤ ((L0503Wq i).toQ : ℝ) := by
  intro i
  have h : (L0503Hi i).toQ - (L0503Cq i).toQ ≤ (L0503Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0503Ctx : NLCtx L0503Cert :=
  mkCtx L0503Cert L0503Hlo L0503Hhi L0503Hwlo L0503Hwhi

/-- **The packed terminal accepts `L0503`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0503Term : pCheckTerm L0503W L0503Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0503TermPos : ∀ x ∈ L0503Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0503Ctx) L0503W_le L0503W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0503Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0503Shape pshapes_len)
    L0503Shape hpos hfoldPS L0503Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0503Bank {x : Fin 6 → ℝ} (hx : x ∈ L0503Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0503TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0504 -/

def L0504Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0504Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0504Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0504Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0504Cert : NLICert6 := mkRad2Cert L0504Lo L0504Hi L0504Cq L0504Wq

def L0504W : Fin 6 → PInt := rad2W L0504Cert

theorem L0504W_le : ∀ i, (L0504Cert.wq i).toQ ≤ (L0504W i).toQ := rad2W_le _

theorem L0504W_nonneg : ∀ i, 0 ≤ (L0504Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0504Wq i).toQ := by fin_cases i <;> norm_num [L0504Wq, QR.toQ]
  exact h

theorem L0504Shape : L0504Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0504Hlo : ∀ i, ((L0504Lo i).toQ : ℝ) ≤ ((L0504Cq i).toQ : ℝ) := by
  intro i
  have h : (L0504Lo i).toQ ≤ (L0504Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0504Hhi : ∀ i, ((L0504Cq i).toQ : ℝ) ≤ ((L0504Hi i).toQ : ℝ) := by
  intro i
  have h : (L0504Cq i).toQ ≤ (L0504Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0504Hwlo : ∀ i, ((L0504Cq i).toQ : ℝ) - ((L0504Lo i).toQ : ℝ) ≤ ((L0504Wq i).toQ : ℝ) := by
  intro i
  have h : (L0504Cq i).toQ - (L0504Lo i).toQ ≤ (L0504Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0504Hwhi : ∀ i, ((L0504Hi i).toQ : ℝ) - ((L0504Cq i).toQ : ℝ) ≤ ((L0504Wq i).toQ : ℝ) := by
  intro i
  have h : (L0504Hi i).toQ - (L0504Cq i).toQ ≤ (L0504Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0504Ctx : NLCtx L0504Cert :=
  mkCtx L0504Cert L0504Hlo L0504Hhi L0504Hwlo L0504Hwhi

/-- **The packed terminal accepts `L0504`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0504Term : pCheckTerm L0504W L0504Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0504TermPos : ∀ x ∈ L0504Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0504Ctx) L0504W_le L0504W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0504Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0504Shape pshapes_len)
    L0504Shape hpos hfoldPS L0504Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0504Bank {x : Fin 6 → ℝ} (hx : x ∈ L0504Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0504TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0505 -/

def L0505Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0505Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0505Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0505Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0505Cert : NLICert6 := mkRad2Cert L0505Lo L0505Hi L0505Cq L0505Wq

def L0505W : Fin 6 → PInt := rad2W L0505Cert

theorem L0505W_le : ∀ i, (L0505Cert.wq i).toQ ≤ (L0505W i).toQ := rad2W_le _

theorem L0505W_nonneg : ∀ i, 0 ≤ (L0505Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0505Wq i).toQ := by fin_cases i <;> norm_num [L0505Wq, QR.toQ]
  exact h

theorem L0505Shape : L0505Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0505Hlo : ∀ i, ((L0505Lo i).toQ : ℝ) ≤ ((L0505Cq i).toQ : ℝ) := by
  intro i
  have h : (L0505Lo i).toQ ≤ (L0505Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0505Hhi : ∀ i, ((L0505Cq i).toQ : ℝ) ≤ ((L0505Hi i).toQ : ℝ) := by
  intro i
  have h : (L0505Cq i).toQ ≤ (L0505Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0505Hwlo : ∀ i, ((L0505Cq i).toQ : ℝ) - ((L0505Lo i).toQ : ℝ) ≤ ((L0505Wq i).toQ : ℝ) := by
  intro i
  have h : (L0505Cq i).toQ - (L0505Lo i).toQ ≤ (L0505Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0505Hwhi : ∀ i, ((L0505Hi i).toQ : ℝ) - ((L0505Cq i).toQ : ℝ) ≤ ((L0505Wq i).toQ : ℝ) := by
  intro i
  have h : (L0505Hi i).toQ - (L0505Cq i).toQ ≤ (L0505Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0505Ctx : NLCtx L0505Cert :=
  mkCtx L0505Cert L0505Hlo L0505Hhi L0505Hwlo L0505Hwhi

/-- **The packed terminal accepts `L0505`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0505Term : pCheckTerm L0505W L0505Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0505TermPos : ∀ x ∈ L0505Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0505Ctx) L0505W_le L0505W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0505Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0505Shape pshapes_len)
    L0505Shape hpos hfoldPS L0505Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0505Bank {x : Fin 6 → ℝ} (hx : x ∈ L0505Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0505TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0506 -/

def L0506Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0506Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0506Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0506Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0506Cert : NLICert6 := mkRad2Cert L0506Lo L0506Hi L0506Cq L0506Wq

def L0506W : Fin 6 → PInt := rad2W L0506Cert

theorem L0506W_le : ∀ i, (L0506Cert.wq i).toQ ≤ (L0506W i).toQ := rad2W_le _

theorem L0506W_nonneg : ∀ i, 0 ≤ (L0506Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0506Wq i).toQ := by fin_cases i <;> norm_num [L0506Wq, QR.toQ]
  exact h

theorem L0506Shape : L0506Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0506Hlo : ∀ i, ((L0506Lo i).toQ : ℝ) ≤ ((L0506Cq i).toQ : ℝ) := by
  intro i
  have h : (L0506Lo i).toQ ≤ (L0506Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0506Hhi : ∀ i, ((L0506Cq i).toQ : ℝ) ≤ ((L0506Hi i).toQ : ℝ) := by
  intro i
  have h : (L0506Cq i).toQ ≤ (L0506Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0506Hwlo : ∀ i, ((L0506Cq i).toQ : ℝ) - ((L0506Lo i).toQ : ℝ) ≤ ((L0506Wq i).toQ : ℝ) := by
  intro i
  have h : (L0506Cq i).toQ - (L0506Lo i).toQ ≤ (L0506Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0506Hwhi : ∀ i, ((L0506Hi i).toQ : ℝ) - ((L0506Cq i).toQ : ℝ) ≤ ((L0506Wq i).toQ : ℝ) := by
  intro i
  have h : (L0506Hi i).toQ - (L0506Cq i).toQ ≤ (L0506Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0506Ctx : NLCtx L0506Cert :=
  mkCtx L0506Cert L0506Hlo L0506Hhi L0506Hwlo L0506Hwhi

/-- **The packed terminal accepts `L0506`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0506Term : pCheckTerm L0506W L0506Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0506TermPos : ∀ x ∈ L0506Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0506Ctx) L0506W_le L0506W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0506Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0506Shape pshapes_len)
    L0506Shape hpos hfoldPS L0506Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0506Bank {x : Fin 6 → ℝ} (hx : x ∈ L0506Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0506TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0507 -/

def L0507Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0507Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0507Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0507Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0507Cert : NLICert6 := mkRad2Cert L0507Lo L0507Hi L0507Cq L0507Wq

def L0507W : Fin 6 → PInt := rad2W L0507Cert

theorem L0507W_le : ∀ i, (L0507Cert.wq i).toQ ≤ (L0507W i).toQ := rad2W_le _

theorem L0507W_nonneg : ∀ i, 0 ≤ (L0507Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0507Wq i).toQ := by fin_cases i <;> norm_num [L0507Wq, QR.toQ]
  exact h

theorem L0507Shape : L0507Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0507Hlo : ∀ i, ((L0507Lo i).toQ : ℝ) ≤ ((L0507Cq i).toQ : ℝ) := by
  intro i
  have h : (L0507Lo i).toQ ≤ (L0507Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0507Hhi : ∀ i, ((L0507Cq i).toQ : ℝ) ≤ ((L0507Hi i).toQ : ℝ) := by
  intro i
  have h : (L0507Cq i).toQ ≤ (L0507Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0507Hwlo : ∀ i, ((L0507Cq i).toQ : ℝ) - ((L0507Lo i).toQ : ℝ) ≤ ((L0507Wq i).toQ : ℝ) := by
  intro i
  have h : (L0507Cq i).toQ - (L0507Lo i).toQ ≤ (L0507Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0507Hwhi : ∀ i, ((L0507Hi i).toQ : ℝ) - ((L0507Cq i).toQ : ℝ) ≤ ((L0507Wq i).toQ : ℝ) := by
  intro i
  have h : (L0507Hi i).toQ - (L0507Cq i).toQ ≤ (L0507Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0507Ctx : NLCtx L0507Cert :=
  mkCtx L0507Cert L0507Hlo L0507Hhi L0507Hwlo L0507Hwhi

/-- **The packed terminal accepts `L0507`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0507Term : pCheckTerm L0507W L0507Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0507TermPos : ∀ x ∈ L0507Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0507Ctx) L0507W_le L0507W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0507Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0507Shape pshapes_len)
    L0507Shape hpos hfoldPS L0507Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0507Bank {x : Fin 6 → ℝ} (hx : x ∈ L0507Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0507TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0508 -/

def L0508Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0508Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0508Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0508Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0508Cert : NLICert6 := mkRad2Cert L0508Lo L0508Hi L0508Cq L0508Wq

def L0508W : Fin 6 → PInt := rad2W L0508Cert

theorem L0508W_le : ∀ i, (L0508Cert.wq i).toQ ≤ (L0508W i).toQ := rad2W_le _

theorem L0508W_nonneg : ∀ i, 0 ≤ (L0508Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0508Wq i).toQ := by fin_cases i <;> norm_num [L0508Wq, QR.toQ]
  exact h

theorem L0508Shape : L0508Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0508Hlo : ∀ i, ((L0508Lo i).toQ : ℝ) ≤ ((L0508Cq i).toQ : ℝ) := by
  intro i
  have h : (L0508Lo i).toQ ≤ (L0508Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0508Hhi : ∀ i, ((L0508Cq i).toQ : ℝ) ≤ ((L0508Hi i).toQ : ℝ) := by
  intro i
  have h : (L0508Cq i).toQ ≤ (L0508Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0508Hwlo : ∀ i, ((L0508Cq i).toQ : ℝ) - ((L0508Lo i).toQ : ℝ) ≤ ((L0508Wq i).toQ : ℝ) := by
  intro i
  have h : (L0508Cq i).toQ - (L0508Lo i).toQ ≤ (L0508Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0508Hwhi : ∀ i, ((L0508Hi i).toQ : ℝ) - ((L0508Cq i).toQ : ℝ) ≤ ((L0508Wq i).toQ : ℝ) := by
  intro i
  have h : (L0508Hi i).toQ - (L0508Cq i).toQ ≤ (L0508Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0508Ctx : NLCtx L0508Cert :=
  mkCtx L0508Cert L0508Hlo L0508Hhi L0508Hwlo L0508Hwhi

/-- **The packed terminal accepts `L0508`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0508Term : pCheckTerm L0508W L0508Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0508TermPos : ∀ x ∈ L0508Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0508Ctx) L0508W_le L0508W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0508Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0508Shape pshapes_len)
    L0508Shape hpos hfoldPS L0508Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0508Bank {x : Fin 6 → ℝ} (hx : x ∈ L0508Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0508TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0509 -/

def L0509Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0509Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0509Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0509Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0509Cert : NLICert6 := mkRad2Cert L0509Lo L0509Hi L0509Cq L0509Wq

def L0509W : Fin 6 → PInt := rad2W L0509Cert

theorem L0509W_le : ∀ i, (L0509Cert.wq i).toQ ≤ (L0509W i).toQ := rad2W_le _

theorem L0509W_nonneg : ∀ i, 0 ≤ (L0509Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0509Wq i).toQ := by fin_cases i <;> norm_num [L0509Wq, QR.toQ]
  exact h

theorem L0509Shape : L0509Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0509Hlo : ∀ i, ((L0509Lo i).toQ : ℝ) ≤ ((L0509Cq i).toQ : ℝ) := by
  intro i
  have h : (L0509Lo i).toQ ≤ (L0509Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0509Hhi : ∀ i, ((L0509Cq i).toQ : ℝ) ≤ ((L0509Hi i).toQ : ℝ) := by
  intro i
  have h : (L0509Cq i).toQ ≤ (L0509Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0509Hwlo : ∀ i, ((L0509Cq i).toQ : ℝ) - ((L0509Lo i).toQ : ℝ) ≤ ((L0509Wq i).toQ : ℝ) := by
  intro i
  have h : (L0509Cq i).toQ - (L0509Lo i).toQ ≤ (L0509Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0509Hwhi : ∀ i, ((L0509Hi i).toQ : ℝ) - ((L0509Cq i).toQ : ℝ) ≤ ((L0509Wq i).toQ : ℝ) := by
  intro i
  have h : (L0509Hi i).toQ - (L0509Cq i).toQ ≤ (L0509Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0509Ctx : NLCtx L0509Cert :=
  mkCtx L0509Cert L0509Hlo L0509Hhi L0509Hwlo L0509Hwhi

/-- **The packed terminal accepts `L0509`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0509Term : pCheckTerm L0509W L0509Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0509TermPos : ∀ x ∈ L0509Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0509Ctx) L0509W_le L0509W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0509Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0509Shape pshapes_len)
    L0509Shape hpos hfoldPS L0509Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0509Bank {x : Fin 6 → ℝ} (hx : x ∈ L0509Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0509TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0510 -/

def L0510Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0510Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0510Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0510Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0510Cert : NLICert6 := mkRad2Cert L0510Lo L0510Hi L0510Cq L0510Wq

def L0510W : Fin 6 → PInt := rad2W L0510Cert

theorem L0510W_le : ∀ i, (L0510Cert.wq i).toQ ≤ (L0510W i).toQ := rad2W_le _

theorem L0510W_nonneg : ∀ i, 0 ≤ (L0510Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0510Wq i).toQ := by fin_cases i <;> norm_num [L0510Wq, QR.toQ]
  exact h

theorem L0510Shape : L0510Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0510Hlo : ∀ i, ((L0510Lo i).toQ : ℝ) ≤ ((L0510Cq i).toQ : ℝ) := by
  intro i
  have h : (L0510Lo i).toQ ≤ (L0510Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0510Hhi : ∀ i, ((L0510Cq i).toQ : ℝ) ≤ ((L0510Hi i).toQ : ℝ) := by
  intro i
  have h : (L0510Cq i).toQ ≤ (L0510Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0510Hwlo : ∀ i, ((L0510Cq i).toQ : ℝ) - ((L0510Lo i).toQ : ℝ) ≤ ((L0510Wq i).toQ : ℝ) := by
  intro i
  have h : (L0510Cq i).toQ - (L0510Lo i).toQ ≤ (L0510Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0510Hwhi : ∀ i, ((L0510Hi i).toQ : ℝ) - ((L0510Cq i).toQ : ℝ) ≤ ((L0510Wq i).toQ : ℝ) := by
  intro i
  have h : (L0510Hi i).toQ - (L0510Cq i).toQ ≤ (L0510Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0510Ctx : NLCtx L0510Cert :=
  mkCtx L0510Cert L0510Hlo L0510Hhi L0510Hwlo L0510Hwhi

/-- **The packed terminal accepts `L0510`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0510Term : pCheckTerm L0510W L0510Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0510TermPos : ∀ x ∈ L0510Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0510Ctx) L0510W_le L0510W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0510Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0510Shape pshapes_len)
    L0510Shape hpos hfoldPS L0510Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0510Bank {x : Fin 6 → ℝ} (hx : x ∈ L0510Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0510TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0511 -/

def L0511Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0511Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0511Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0511Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0511Cert : NLICert6 := mkRad2Cert L0511Lo L0511Hi L0511Cq L0511Wq

def L0511W : Fin 6 → PInt := rad2W L0511Cert

theorem L0511W_le : ∀ i, (L0511Cert.wq i).toQ ≤ (L0511W i).toQ := rad2W_le _

theorem L0511W_nonneg : ∀ i, 0 ≤ (L0511Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0511Wq i).toQ := by fin_cases i <;> norm_num [L0511Wq, QR.toQ]
  exact h

theorem L0511Shape : L0511Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0511Hlo : ∀ i, ((L0511Lo i).toQ : ℝ) ≤ ((L0511Cq i).toQ : ℝ) := by
  intro i
  have h : (L0511Lo i).toQ ≤ (L0511Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0511Hhi : ∀ i, ((L0511Cq i).toQ : ℝ) ≤ ((L0511Hi i).toQ : ℝ) := by
  intro i
  have h : (L0511Cq i).toQ ≤ (L0511Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0511Hwlo : ∀ i, ((L0511Cq i).toQ : ℝ) - ((L0511Lo i).toQ : ℝ) ≤ ((L0511Wq i).toQ : ℝ) := by
  intro i
  have h : (L0511Cq i).toQ - (L0511Lo i).toQ ≤ (L0511Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0511Hwhi : ∀ i, ((L0511Hi i).toQ : ℝ) - ((L0511Cq i).toQ : ℝ) ≤ ((L0511Wq i).toQ : ℝ) := by
  intro i
  have h : (L0511Hi i).toQ - (L0511Cq i).toQ ≤ (L0511Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0511Ctx : NLCtx L0511Cert :=
  mkCtx L0511Cert L0511Hlo L0511Hhi L0511Hwlo L0511Hwhi

/-- **The packed terminal accepts `L0511`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0511Term : pCheckTerm L0511W L0511Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0511TermPos : ∀ x ∈ L0511Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0511Ctx) L0511W_le L0511W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0511Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0511Shape pshapes_len)
    L0511Shape hpos hfoldPS L0511Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0511Bank {x : Fin 6 → ℝ} (hx : x ∈ L0511Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0511TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
