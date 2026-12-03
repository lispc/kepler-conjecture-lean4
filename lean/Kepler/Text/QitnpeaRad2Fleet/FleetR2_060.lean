/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_060 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0960 -/

def L0960Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L0960Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0960Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L0960Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0960Cert : NLICert6 := mkRad2Cert L0960Lo L0960Hi L0960Cq L0960Wq

def L0960W : Fin 6 → PInt := rad2W L0960Cert

theorem L0960W_le : ∀ i, (L0960Cert.wq i).toQ ≤ (L0960W i).toQ := rad2W_le _

theorem L0960W_nonneg : ∀ i, 0 ≤ (L0960Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0960Wq i).toQ := by fin_cases i <;> norm_num [L0960Wq, QR.toQ]
  exact h

theorem L0960Shape : L0960Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0960Hlo : ∀ i, ((L0960Lo i).toQ : ℝ) ≤ ((L0960Cq i).toQ : ℝ) := by
  intro i
  have h : (L0960Lo i).toQ ≤ (L0960Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0960Hhi : ∀ i, ((L0960Cq i).toQ : ℝ) ≤ ((L0960Hi i).toQ : ℝ) := by
  intro i
  have h : (L0960Cq i).toQ ≤ (L0960Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0960Hwlo : ∀ i, ((L0960Cq i).toQ : ℝ) - ((L0960Lo i).toQ : ℝ) ≤ ((L0960Wq i).toQ : ℝ) := by
  intro i
  have h : (L0960Cq i).toQ - (L0960Lo i).toQ ≤ (L0960Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0960Hwhi : ∀ i, ((L0960Hi i).toQ : ℝ) - ((L0960Cq i).toQ : ℝ) ≤ ((L0960Wq i).toQ : ℝ) := by
  intro i
  have h : (L0960Hi i).toQ - (L0960Cq i).toQ ≤ (L0960Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0960Ctx : NLCtx L0960Cert :=
  mkCtx L0960Cert L0960Hlo L0960Hhi L0960Hwlo L0960Hwhi

/-- **The packed terminal accepts `L0960`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0960Term : pCheckTerm L0960W L0960Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0960TermPos : ∀ x ∈ L0960Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0960Ctx) L0960W_le L0960W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0960Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0960Shape pshapes_len)
    L0960Shape hpos hfoldPS L0960Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0960Bank {x : Fin 6 → ℝ} (hx : x ∈ L0960Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0960TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0961 -/

def L0961Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L0961Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0961Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L0961Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0961Cert : NLICert6 := mkRad2Cert L0961Lo L0961Hi L0961Cq L0961Wq

def L0961W : Fin 6 → PInt := rad2W L0961Cert

theorem L0961W_le : ∀ i, (L0961Cert.wq i).toQ ≤ (L0961W i).toQ := rad2W_le _

theorem L0961W_nonneg : ∀ i, 0 ≤ (L0961Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0961Wq i).toQ := by fin_cases i <;> norm_num [L0961Wq, QR.toQ]
  exact h

theorem L0961Shape : L0961Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0961Hlo : ∀ i, ((L0961Lo i).toQ : ℝ) ≤ ((L0961Cq i).toQ : ℝ) := by
  intro i
  have h : (L0961Lo i).toQ ≤ (L0961Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0961Hhi : ∀ i, ((L0961Cq i).toQ : ℝ) ≤ ((L0961Hi i).toQ : ℝ) := by
  intro i
  have h : (L0961Cq i).toQ ≤ (L0961Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0961Hwlo : ∀ i, ((L0961Cq i).toQ : ℝ) - ((L0961Lo i).toQ : ℝ) ≤ ((L0961Wq i).toQ : ℝ) := by
  intro i
  have h : (L0961Cq i).toQ - (L0961Lo i).toQ ≤ (L0961Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0961Hwhi : ∀ i, ((L0961Hi i).toQ : ℝ) - ((L0961Cq i).toQ : ℝ) ≤ ((L0961Wq i).toQ : ℝ) := by
  intro i
  have h : (L0961Hi i).toQ - (L0961Cq i).toQ ≤ (L0961Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0961Ctx : NLCtx L0961Cert :=
  mkCtx L0961Cert L0961Hlo L0961Hhi L0961Hwlo L0961Hwhi

/-- **The packed terminal accepts `L0961`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0961Term : pCheckTerm L0961W L0961Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0961TermPos : ∀ x ∈ L0961Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0961Ctx) L0961W_le L0961W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0961Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0961Shape pshapes_len)
    L0961Shape hpos hfoldPS L0961Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0961Bank {x : Fin 6 → ℝ} (hx : x ∈ L0961Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0961TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0962 -/

def L0962Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L0962Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0962Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L0962Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0962Cert : NLICert6 := mkRad2Cert L0962Lo L0962Hi L0962Cq L0962Wq

def L0962W : Fin 6 → PInt := rad2W L0962Cert

theorem L0962W_le : ∀ i, (L0962Cert.wq i).toQ ≤ (L0962W i).toQ := rad2W_le _

theorem L0962W_nonneg : ∀ i, 0 ≤ (L0962Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0962Wq i).toQ := by fin_cases i <;> norm_num [L0962Wq, QR.toQ]
  exact h

theorem L0962Shape : L0962Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0962Hlo : ∀ i, ((L0962Lo i).toQ : ℝ) ≤ ((L0962Cq i).toQ : ℝ) := by
  intro i
  have h : (L0962Lo i).toQ ≤ (L0962Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0962Hhi : ∀ i, ((L0962Cq i).toQ : ℝ) ≤ ((L0962Hi i).toQ : ℝ) := by
  intro i
  have h : (L0962Cq i).toQ ≤ (L0962Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0962Hwlo : ∀ i, ((L0962Cq i).toQ : ℝ) - ((L0962Lo i).toQ : ℝ) ≤ ((L0962Wq i).toQ : ℝ) := by
  intro i
  have h : (L0962Cq i).toQ - (L0962Lo i).toQ ≤ (L0962Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0962Hwhi : ∀ i, ((L0962Hi i).toQ : ℝ) - ((L0962Cq i).toQ : ℝ) ≤ ((L0962Wq i).toQ : ℝ) := by
  intro i
  have h : (L0962Hi i).toQ - (L0962Cq i).toQ ≤ (L0962Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0962Ctx : NLCtx L0962Cert :=
  mkCtx L0962Cert L0962Hlo L0962Hhi L0962Hwlo L0962Hwhi

/-- **The packed terminal accepts `L0962`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0962Term : pCheckTerm L0962W L0962Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0962TermPos : ∀ x ∈ L0962Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0962Ctx) L0962W_le L0962W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0962Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0962Shape pshapes_len)
    L0962Shape hpos hfoldPS L0962Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0962Bank {x : Fin 6 → ℝ} (hx : x ∈ L0962Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0962TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0963 -/

def L0963Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0963Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0963Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L0963Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0963Cert : NLICert6 := mkRad2Cert L0963Lo L0963Hi L0963Cq L0963Wq

def L0963W : Fin 6 → PInt := rad2W L0963Cert

theorem L0963W_le : ∀ i, (L0963Cert.wq i).toQ ≤ (L0963W i).toQ := rad2W_le _

theorem L0963W_nonneg : ∀ i, 0 ≤ (L0963Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0963Wq i).toQ := by fin_cases i <;> norm_num [L0963Wq, QR.toQ]
  exact h

theorem L0963Shape : L0963Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0963Hlo : ∀ i, ((L0963Lo i).toQ : ℝ) ≤ ((L0963Cq i).toQ : ℝ) := by
  intro i
  have h : (L0963Lo i).toQ ≤ (L0963Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0963Hhi : ∀ i, ((L0963Cq i).toQ : ℝ) ≤ ((L0963Hi i).toQ : ℝ) := by
  intro i
  have h : (L0963Cq i).toQ ≤ (L0963Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0963Hwlo : ∀ i, ((L0963Cq i).toQ : ℝ) - ((L0963Lo i).toQ : ℝ) ≤ ((L0963Wq i).toQ : ℝ) := by
  intro i
  have h : (L0963Cq i).toQ - (L0963Lo i).toQ ≤ (L0963Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0963Hwhi : ∀ i, ((L0963Hi i).toQ : ℝ) - ((L0963Cq i).toQ : ℝ) ≤ ((L0963Wq i).toQ : ℝ) := by
  intro i
  have h : (L0963Hi i).toQ - (L0963Cq i).toQ ≤ (L0963Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0963Ctx : NLCtx L0963Cert :=
  mkCtx L0963Cert L0963Hlo L0963Hhi L0963Hwlo L0963Hwhi

/-- **The packed terminal accepts `L0963`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0963Term : pCheckTerm L0963W L0963Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0963TermPos : ∀ x ∈ L0963Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0963Ctx) L0963W_le L0963W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0963Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0963Shape pshapes_len)
    L0963Shape hpos hfoldPS L0963Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0963Bank {x : Fin 6 → ℝ} (hx : x ∈ L0963Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0963TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0964 -/

def L0964Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0964Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0964Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L0964Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0964Cert : NLICert6 := mkRad2Cert L0964Lo L0964Hi L0964Cq L0964Wq

def L0964W : Fin 6 → PInt := rad2W L0964Cert

theorem L0964W_le : ∀ i, (L0964Cert.wq i).toQ ≤ (L0964W i).toQ := rad2W_le _

theorem L0964W_nonneg : ∀ i, 0 ≤ (L0964Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0964Wq i).toQ := by fin_cases i <;> norm_num [L0964Wq, QR.toQ]
  exact h

theorem L0964Shape : L0964Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0964Hlo : ∀ i, ((L0964Lo i).toQ : ℝ) ≤ ((L0964Cq i).toQ : ℝ) := by
  intro i
  have h : (L0964Lo i).toQ ≤ (L0964Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0964Hhi : ∀ i, ((L0964Cq i).toQ : ℝ) ≤ ((L0964Hi i).toQ : ℝ) := by
  intro i
  have h : (L0964Cq i).toQ ≤ (L0964Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0964Hwlo : ∀ i, ((L0964Cq i).toQ : ℝ) - ((L0964Lo i).toQ : ℝ) ≤ ((L0964Wq i).toQ : ℝ) := by
  intro i
  have h : (L0964Cq i).toQ - (L0964Lo i).toQ ≤ (L0964Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0964Hwhi : ∀ i, ((L0964Hi i).toQ : ℝ) - ((L0964Cq i).toQ : ℝ) ≤ ((L0964Wq i).toQ : ℝ) := by
  intro i
  have h : (L0964Hi i).toQ - (L0964Cq i).toQ ≤ (L0964Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0964Ctx : NLCtx L0964Cert :=
  mkCtx L0964Cert L0964Hlo L0964Hhi L0964Hwlo L0964Hwhi

/-- **The packed terminal accepts `L0964`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0964Term : pCheckTerm L0964W L0964Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0964TermPos : ∀ x ∈ L0964Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0964Ctx) L0964W_le L0964W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0964Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0964Shape pshapes_len)
    L0964Shape hpos hfoldPS L0964Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0964Bank {x : Fin 6 → ℝ} (hx : x ∈ L0964Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0964TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0965 -/

def L0965Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0965Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0965Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L0965Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0965Cert : NLICert6 := mkRad2Cert L0965Lo L0965Hi L0965Cq L0965Wq

def L0965W : Fin 6 → PInt := rad2W L0965Cert

theorem L0965W_le : ∀ i, (L0965Cert.wq i).toQ ≤ (L0965W i).toQ := rad2W_le _

theorem L0965W_nonneg : ∀ i, 0 ≤ (L0965Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0965Wq i).toQ := by fin_cases i <;> norm_num [L0965Wq, QR.toQ]
  exact h

theorem L0965Shape : L0965Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0965Hlo : ∀ i, ((L0965Lo i).toQ : ℝ) ≤ ((L0965Cq i).toQ : ℝ) := by
  intro i
  have h : (L0965Lo i).toQ ≤ (L0965Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0965Hhi : ∀ i, ((L0965Cq i).toQ : ℝ) ≤ ((L0965Hi i).toQ : ℝ) := by
  intro i
  have h : (L0965Cq i).toQ ≤ (L0965Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0965Hwlo : ∀ i, ((L0965Cq i).toQ : ℝ) - ((L0965Lo i).toQ : ℝ) ≤ ((L0965Wq i).toQ : ℝ) := by
  intro i
  have h : (L0965Cq i).toQ - (L0965Lo i).toQ ≤ (L0965Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0965Hwhi : ∀ i, ((L0965Hi i).toQ : ℝ) - ((L0965Cq i).toQ : ℝ) ≤ ((L0965Wq i).toQ : ℝ) := by
  intro i
  have h : (L0965Hi i).toQ - (L0965Cq i).toQ ≤ (L0965Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0965Ctx : NLCtx L0965Cert :=
  mkCtx L0965Cert L0965Hlo L0965Hhi L0965Hwlo L0965Hwhi

/-- **The packed terminal accepts `L0965`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0965Term : pCheckTerm L0965W L0965Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0965TermPos : ∀ x ∈ L0965Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0965Ctx) L0965W_le L0965W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0965Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0965Shape pshapes_len)
    L0965Shape hpos hfoldPS L0965Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0965Bank {x : Fin 6 → ℝ} (hx : x ∈ L0965Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0965TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0966 -/

def L0966Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0966Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L0966Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0966Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0966Cert : NLICert6 := mkRad2Cert L0966Lo L0966Hi L0966Cq L0966Wq

def L0966W : Fin 6 → PInt := rad2W L0966Cert

theorem L0966W_le : ∀ i, (L0966Cert.wq i).toQ ≤ (L0966W i).toQ := rad2W_le _

theorem L0966W_nonneg : ∀ i, 0 ≤ (L0966Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0966Wq i).toQ := by fin_cases i <;> norm_num [L0966Wq, QR.toQ]
  exact h

theorem L0966Shape : L0966Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0966Hlo : ∀ i, ((L0966Lo i).toQ : ℝ) ≤ ((L0966Cq i).toQ : ℝ) := by
  intro i
  have h : (L0966Lo i).toQ ≤ (L0966Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0966Hhi : ∀ i, ((L0966Cq i).toQ : ℝ) ≤ ((L0966Hi i).toQ : ℝ) := by
  intro i
  have h : (L0966Cq i).toQ ≤ (L0966Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0966Hwlo : ∀ i, ((L0966Cq i).toQ : ℝ) - ((L0966Lo i).toQ : ℝ) ≤ ((L0966Wq i).toQ : ℝ) := by
  intro i
  have h : (L0966Cq i).toQ - (L0966Lo i).toQ ≤ (L0966Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0966Hwhi : ∀ i, ((L0966Hi i).toQ : ℝ) - ((L0966Cq i).toQ : ℝ) ≤ ((L0966Wq i).toQ : ℝ) := by
  intro i
  have h : (L0966Hi i).toQ - (L0966Cq i).toQ ≤ (L0966Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0966Ctx : NLCtx L0966Cert :=
  mkCtx L0966Cert L0966Hlo L0966Hhi L0966Hwlo L0966Hwhi

/-- **The packed terminal accepts `L0966`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0966Term : pCheckTerm L0966W L0966Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0966TermPos : ∀ x ∈ L0966Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0966Ctx) L0966W_le L0966W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0966Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0966Shape pshapes_len)
    L0966Shape hpos hfoldPS L0966Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0966Bank {x : Fin 6 → ℝ} (hx : x ∈ L0966Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0966TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0967 -/

def L0967Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0967Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L0967Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0967Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0967Cert : NLICert6 := mkRad2Cert L0967Lo L0967Hi L0967Cq L0967Wq

def L0967W : Fin 6 → PInt := rad2W L0967Cert

theorem L0967W_le : ∀ i, (L0967Cert.wq i).toQ ≤ (L0967W i).toQ := rad2W_le _

theorem L0967W_nonneg : ∀ i, 0 ≤ (L0967Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0967Wq i).toQ := by fin_cases i <;> norm_num [L0967Wq, QR.toQ]
  exact h

theorem L0967Shape : L0967Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0967Hlo : ∀ i, ((L0967Lo i).toQ : ℝ) ≤ ((L0967Cq i).toQ : ℝ) := by
  intro i
  have h : (L0967Lo i).toQ ≤ (L0967Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0967Hhi : ∀ i, ((L0967Cq i).toQ : ℝ) ≤ ((L0967Hi i).toQ : ℝ) := by
  intro i
  have h : (L0967Cq i).toQ ≤ (L0967Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0967Hwlo : ∀ i, ((L0967Cq i).toQ : ℝ) - ((L0967Lo i).toQ : ℝ) ≤ ((L0967Wq i).toQ : ℝ) := by
  intro i
  have h : (L0967Cq i).toQ - (L0967Lo i).toQ ≤ (L0967Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0967Hwhi : ∀ i, ((L0967Hi i).toQ : ℝ) - ((L0967Cq i).toQ : ℝ) ≤ ((L0967Wq i).toQ : ℝ) := by
  intro i
  have h : (L0967Hi i).toQ - (L0967Cq i).toQ ≤ (L0967Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0967Ctx : NLCtx L0967Cert :=
  mkCtx L0967Cert L0967Hlo L0967Hhi L0967Hwlo L0967Hwhi

/-- **The packed terminal accepts `L0967`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0967Term : pCheckTerm L0967W L0967Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0967TermPos : ∀ x ∈ L0967Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0967Ctx) L0967W_le L0967W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0967Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0967Shape pshapes_len)
    L0967Shape hpos hfoldPS L0967Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0967Bank {x : Fin 6 → ℝ} (hx : x ∈ L0967Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0967TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0968 -/

def L0968Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L0968Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0968Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L0968Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0968Cert : NLICert6 := mkRad2Cert L0968Lo L0968Hi L0968Cq L0968Wq

def L0968W : Fin 6 → PInt := rad2W L0968Cert

theorem L0968W_le : ∀ i, (L0968Cert.wq i).toQ ≤ (L0968W i).toQ := rad2W_le _

theorem L0968W_nonneg : ∀ i, 0 ≤ (L0968Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0968Wq i).toQ := by fin_cases i <;> norm_num [L0968Wq, QR.toQ]
  exact h

theorem L0968Shape : L0968Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0968Hlo : ∀ i, ((L0968Lo i).toQ : ℝ) ≤ ((L0968Cq i).toQ : ℝ) := by
  intro i
  have h : (L0968Lo i).toQ ≤ (L0968Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0968Hhi : ∀ i, ((L0968Cq i).toQ : ℝ) ≤ ((L0968Hi i).toQ : ℝ) := by
  intro i
  have h : (L0968Cq i).toQ ≤ (L0968Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0968Hwlo : ∀ i, ((L0968Cq i).toQ : ℝ) - ((L0968Lo i).toQ : ℝ) ≤ ((L0968Wq i).toQ : ℝ) := by
  intro i
  have h : (L0968Cq i).toQ - (L0968Lo i).toQ ≤ (L0968Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0968Hwhi : ∀ i, ((L0968Hi i).toQ : ℝ) - ((L0968Cq i).toQ : ℝ) ≤ ((L0968Wq i).toQ : ℝ) := by
  intro i
  have h : (L0968Hi i).toQ - (L0968Cq i).toQ ≤ (L0968Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0968Ctx : NLCtx L0968Cert :=
  mkCtx L0968Cert L0968Hlo L0968Hhi L0968Hwlo L0968Hwhi

/-- **The packed terminal accepts `L0968`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0968Term : pCheckTerm L0968W L0968Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0968TermPos : ∀ x ∈ L0968Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0968Ctx) L0968W_le L0968W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0968Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0968Shape pshapes_len)
    L0968Shape hpos hfoldPS L0968Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0968Bank {x : Fin 6 → ℝ} (hx : x ∈ L0968Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0968TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0969 -/

def L0969Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L0969Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0969Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L0969Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0969Cert : NLICert6 := mkRad2Cert L0969Lo L0969Hi L0969Cq L0969Wq

def L0969W : Fin 6 → PInt := rad2W L0969Cert

theorem L0969W_le : ∀ i, (L0969Cert.wq i).toQ ≤ (L0969W i).toQ := rad2W_le _

theorem L0969W_nonneg : ∀ i, 0 ≤ (L0969Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0969Wq i).toQ := by fin_cases i <;> norm_num [L0969Wq, QR.toQ]
  exact h

theorem L0969Shape : L0969Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0969Hlo : ∀ i, ((L0969Lo i).toQ : ℝ) ≤ ((L0969Cq i).toQ : ℝ) := by
  intro i
  have h : (L0969Lo i).toQ ≤ (L0969Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0969Hhi : ∀ i, ((L0969Cq i).toQ : ℝ) ≤ ((L0969Hi i).toQ : ℝ) := by
  intro i
  have h : (L0969Cq i).toQ ≤ (L0969Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0969Hwlo : ∀ i, ((L0969Cq i).toQ : ℝ) - ((L0969Lo i).toQ : ℝ) ≤ ((L0969Wq i).toQ : ℝ) := by
  intro i
  have h : (L0969Cq i).toQ - (L0969Lo i).toQ ≤ (L0969Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0969Hwhi : ∀ i, ((L0969Hi i).toQ : ℝ) - ((L0969Cq i).toQ : ℝ) ≤ ((L0969Wq i).toQ : ℝ) := by
  intro i
  have h : (L0969Hi i).toQ - (L0969Cq i).toQ ≤ (L0969Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0969Ctx : NLCtx L0969Cert :=
  mkCtx L0969Cert L0969Hlo L0969Hhi L0969Hwlo L0969Hwhi

/-- **The packed terminal accepts `L0969`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0969Term : pCheckTerm L0969W L0969Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0969TermPos : ∀ x ∈ L0969Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0969Ctx) L0969W_le L0969W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0969Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0969Shape pshapes_len)
    L0969Shape hpos hfoldPS L0969Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0969Bank {x : Fin 6 → ℝ} (hx : x ∈ L0969Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0969TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0970 -/

def L0970Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L0970Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0970Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L0970Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0970Cert : NLICert6 := mkRad2Cert L0970Lo L0970Hi L0970Cq L0970Wq

def L0970W : Fin 6 → PInt := rad2W L0970Cert

theorem L0970W_le : ∀ i, (L0970Cert.wq i).toQ ≤ (L0970W i).toQ := rad2W_le _

theorem L0970W_nonneg : ∀ i, 0 ≤ (L0970Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0970Wq i).toQ := by fin_cases i <;> norm_num [L0970Wq, QR.toQ]
  exact h

theorem L0970Shape : L0970Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0970Hlo : ∀ i, ((L0970Lo i).toQ : ℝ) ≤ ((L0970Cq i).toQ : ℝ) := by
  intro i
  have h : (L0970Lo i).toQ ≤ (L0970Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0970Hhi : ∀ i, ((L0970Cq i).toQ : ℝ) ≤ ((L0970Hi i).toQ : ℝ) := by
  intro i
  have h : (L0970Cq i).toQ ≤ (L0970Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0970Hwlo : ∀ i, ((L0970Cq i).toQ : ℝ) - ((L0970Lo i).toQ : ℝ) ≤ ((L0970Wq i).toQ : ℝ) := by
  intro i
  have h : (L0970Cq i).toQ - (L0970Lo i).toQ ≤ (L0970Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0970Hwhi : ∀ i, ((L0970Hi i).toQ : ℝ) - ((L0970Cq i).toQ : ℝ) ≤ ((L0970Wq i).toQ : ℝ) := by
  intro i
  have h : (L0970Hi i).toQ - (L0970Cq i).toQ ≤ (L0970Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0970Ctx : NLCtx L0970Cert :=
  mkCtx L0970Cert L0970Hlo L0970Hhi L0970Hwlo L0970Hwhi

/-- **The packed terminal accepts `L0970`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0970Term : pCheckTerm L0970W L0970Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0970TermPos : ∀ x ∈ L0970Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0970Ctx) L0970W_le L0970W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0970Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0970Shape pshapes_len)
    L0970Shape hpos hfoldPS L0970Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0970Bank {x : Fin 6 → ℝ} (hx : x ∈ L0970Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0970TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0971 -/

def L0971Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L0971Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0971Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L0971Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0971Cert : NLICert6 := mkRad2Cert L0971Lo L0971Hi L0971Cq L0971Wq

def L0971W : Fin 6 → PInt := rad2W L0971Cert

theorem L0971W_le : ∀ i, (L0971Cert.wq i).toQ ≤ (L0971W i).toQ := rad2W_le _

theorem L0971W_nonneg : ∀ i, 0 ≤ (L0971Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0971Wq i).toQ := by fin_cases i <;> norm_num [L0971Wq, QR.toQ]
  exact h

theorem L0971Shape : L0971Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0971Hlo : ∀ i, ((L0971Lo i).toQ : ℝ) ≤ ((L0971Cq i).toQ : ℝ) := by
  intro i
  have h : (L0971Lo i).toQ ≤ (L0971Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0971Hhi : ∀ i, ((L0971Cq i).toQ : ℝ) ≤ ((L0971Hi i).toQ : ℝ) := by
  intro i
  have h : (L0971Cq i).toQ ≤ (L0971Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0971Hwlo : ∀ i, ((L0971Cq i).toQ : ℝ) - ((L0971Lo i).toQ : ℝ) ≤ ((L0971Wq i).toQ : ℝ) := by
  intro i
  have h : (L0971Cq i).toQ - (L0971Lo i).toQ ≤ (L0971Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0971Hwhi : ∀ i, ((L0971Hi i).toQ : ℝ) - ((L0971Cq i).toQ : ℝ) ≤ ((L0971Wq i).toQ : ℝ) := by
  intro i
  have h : (L0971Hi i).toQ - (L0971Cq i).toQ ≤ (L0971Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0971Ctx : NLCtx L0971Cert :=
  mkCtx L0971Cert L0971Hlo L0971Hhi L0971Hwlo L0971Hwhi

/-- **The packed terminal accepts `L0971`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0971Term : pCheckTerm L0971W L0971Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0971TermPos : ∀ x ∈ L0971Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0971Ctx) L0971W_le L0971W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0971Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0971Shape pshapes_len)
    L0971Shape hpos hfoldPS L0971Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0971Bank {x : Fin 6 → ℝ} (hx : x ∈ L0971Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0971TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0972 -/

def L0972Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0972Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L0972Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0972Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0972Cert : NLICert6 := mkRad2Cert L0972Lo L0972Hi L0972Cq L0972Wq

def L0972W : Fin 6 → PInt := rad2W L0972Cert

theorem L0972W_le : ∀ i, (L0972Cert.wq i).toQ ≤ (L0972W i).toQ := rad2W_le _

theorem L0972W_nonneg : ∀ i, 0 ≤ (L0972Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0972Wq i).toQ := by fin_cases i <;> norm_num [L0972Wq, QR.toQ]
  exact h

theorem L0972Shape : L0972Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0972Hlo : ∀ i, ((L0972Lo i).toQ : ℝ) ≤ ((L0972Cq i).toQ : ℝ) := by
  intro i
  have h : (L0972Lo i).toQ ≤ (L0972Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0972Hhi : ∀ i, ((L0972Cq i).toQ : ℝ) ≤ ((L0972Hi i).toQ : ℝ) := by
  intro i
  have h : (L0972Cq i).toQ ≤ (L0972Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0972Hwlo : ∀ i, ((L0972Cq i).toQ : ℝ) - ((L0972Lo i).toQ : ℝ) ≤ ((L0972Wq i).toQ : ℝ) := by
  intro i
  have h : (L0972Cq i).toQ - (L0972Lo i).toQ ≤ (L0972Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0972Hwhi : ∀ i, ((L0972Hi i).toQ : ℝ) - ((L0972Cq i).toQ : ℝ) ≤ ((L0972Wq i).toQ : ℝ) := by
  intro i
  have h : (L0972Hi i).toQ - (L0972Cq i).toQ ≤ (L0972Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0972Ctx : NLCtx L0972Cert :=
  mkCtx L0972Cert L0972Hlo L0972Hhi L0972Hwlo L0972Hwhi

/-- **The packed terminal accepts `L0972`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0972Term : pCheckTerm L0972W L0972Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0972TermPos : ∀ x ∈ L0972Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0972Ctx) L0972W_le L0972W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0972Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0972Shape pshapes_len)
    L0972Shape hpos hfoldPS L0972Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0972Bank {x : Fin 6 → ℝ} (hx : x ∈ L0972Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0972TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0973 -/

def L0973Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0973Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L0973Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0973Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0973Cert : NLICert6 := mkRad2Cert L0973Lo L0973Hi L0973Cq L0973Wq

def L0973W : Fin 6 → PInt := rad2W L0973Cert

theorem L0973W_le : ∀ i, (L0973Cert.wq i).toQ ≤ (L0973W i).toQ := rad2W_le _

theorem L0973W_nonneg : ∀ i, 0 ≤ (L0973Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0973Wq i).toQ := by fin_cases i <;> norm_num [L0973Wq, QR.toQ]
  exact h

theorem L0973Shape : L0973Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0973Hlo : ∀ i, ((L0973Lo i).toQ : ℝ) ≤ ((L0973Cq i).toQ : ℝ) := by
  intro i
  have h : (L0973Lo i).toQ ≤ (L0973Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0973Hhi : ∀ i, ((L0973Cq i).toQ : ℝ) ≤ ((L0973Hi i).toQ : ℝ) := by
  intro i
  have h : (L0973Cq i).toQ ≤ (L0973Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0973Hwlo : ∀ i, ((L0973Cq i).toQ : ℝ) - ((L0973Lo i).toQ : ℝ) ≤ ((L0973Wq i).toQ : ℝ) := by
  intro i
  have h : (L0973Cq i).toQ - (L0973Lo i).toQ ≤ (L0973Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0973Hwhi : ∀ i, ((L0973Hi i).toQ : ℝ) - ((L0973Cq i).toQ : ℝ) ≤ ((L0973Wq i).toQ : ℝ) := by
  intro i
  have h : (L0973Hi i).toQ - (L0973Cq i).toQ ≤ (L0973Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0973Ctx : NLCtx L0973Cert :=
  mkCtx L0973Cert L0973Hlo L0973Hhi L0973Hwlo L0973Hwhi

/-- **The packed terminal accepts `L0973`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0973Term : pCheckTerm L0973W L0973Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0973TermPos : ∀ x ∈ L0973Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0973Ctx) L0973W_le L0973W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0973Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0973Shape pshapes_len)
    L0973Shape hpos hfoldPS L0973Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0973Bank {x : Fin 6 → ℝ} (hx : x ∈ L0973Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0973TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0974 -/

def L0974Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0974Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L0974Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0974Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0974Cert : NLICert6 := mkRad2Cert L0974Lo L0974Hi L0974Cq L0974Wq

def L0974W : Fin 6 → PInt := rad2W L0974Cert

theorem L0974W_le : ∀ i, (L0974Cert.wq i).toQ ≤ (L0974W i).toQ := rad2W_le _

theorem L0974W_nonneg : ∀ i, 0 ≤ (L0974Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0974Wq i).toQ := by fin_cases i <;> norm_num [L0974Wq, QR.toQ]
  exact h

theorem L0974Shape : L0974Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0974Hlo : ∀ i, ((L0974Lo i).toQ : ℝ) ≤ ((L0974Cq i).toQ : ℝ) := by
  intro i
  have h : (L0974Lo i).toQ ≤ (L0974Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0974Hhi : ∀ i, ((L0974Cq i).toQ : ℝ) ≤ ((L0974Hi i).toQ : ℝ) := by
  intro i
  have h : (L0974Cq i).toQ ≤ (L0974Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0974Hwlo : ∀ i, ((L0974Cq i).toQ : ℝ) - ((L0974Lo i).toQ : ℝ) ≤ ((L0974Wq i).toQ : ℝ) := by
  intro i
  have h : (L0974Cq i).toQ - (L0974Lo i).toQ ≤ (L0974Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0974Hwhi : ∀ i, ((L0974Hi i).toQ : ℝ) - ((L0974Cq i).toQ : ℝ) ≤ ((L0974Wq i).toQ : ℝ) := by
  intro i
  have h : (L0974Hi i).toQ - (L0974Cq i).toQ ≤ (L0974Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0974Ctx : NLCtx L0974Cert :=
  mkCtx L0974Cert L0974Hlo L0974Hhi L0974Hwlo L0974Hwhi

/-- **The packed terminal accepts `L0974`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0974Term : pCheckTerm L0974W L0974Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0974TermPos : ∀ x ∈ L0974Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0974Ctx) L0974W_le L0974W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0974Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0974Shape pshapes_len)
    L0974Shape hpos hfoldPS L0974Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0974Bank {x : Fin 6 → ℝ} (hx : x ∈ L0974Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0974TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0975 -/

def L0975Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0975Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L0975Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0975Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0975Cert : NLICert6 := mkRad2Cert L0975Lo L0975Hi L0975Cq L0975Wq

def L0975W : Fin 6 → PInt := rad2W L0975Cert

theorem L0975W_le : ∀ i, (L0975Cert.wq i).toQ ≤ (L0975W i).toQ := rad2W_le _

theorem L0975W_nonneg : ∀ i, 0 ≤ (L0975Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0975Wq i).toQ := by fin_cases i <;> norm_num [L0975Wq, QR.toQ]
  exact h

theorem L0975Shape : L0975Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0975Hlo : ∀ i, ((L0975Lo i).toQ : ℝ) ≤ ((L0975Cq i).toQ : ℝ) := by
  intro i
  have h : (L0975Lo i).toQ ≤ (L0975Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0975Hhi : ∀ i, ((L0975Cq i).toQ : ℝ) ≤ ((L0975Hi i).toQ : ℝ) := by
  intro i
  have h : (L0975Cq i).toQ ≤ (L0975Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0975Hwlo : ∀ i, ((L0975Cq i).toQ : ℝ) - ((L0975Lo i).toQ : ℝ) ≤ ((L0975Wq i).toQ : ℝ) := by
  intro i
  have h : (L0975Cq i).toQ - (L0975Lo i).toQ ≤ (L0975Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0975Hwhi : ∀ i, ((L0975Hi i).toQ : ℝ) - ((L0975Cq i).toQ : ℝ) ≤ ((L0975Wq i).toQ : ℝ) := by
  intro i
  have h : (L0975Hi i).toQ - (L0975Cq i).toQ ≤ (L0975Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0975Ctx : NLCtx L0975Cert :=
  mkCtx L0975Cert L0975Hlo L0975Hhi L0975Hwlo L0975Hwhi

/-- **The packed terminal accepts `L0975`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0975Term : pCheckTerm L0975W L0975Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0975TermPos : ∀ x ∈ L0975Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0975Ctx) L0975W_le L0975W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0975Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0975Shape pshapes_len)
    L0975Shape hpos hfoldPS L0975Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0975Bank {x : Fin 6 → ℝ} (hx : x ∈ L0975Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0975TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
