/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_185 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2960 -/

def L2960Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2960Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2960Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2960Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2960Cert : NLICert6 := mkRad2Cert L2960Lo L2960Hi L2960Cq L2960Wq

def L2960W : Fin 6 → PInt := rad2W L2960Cert

theorem L2960W_le : ∀ i, (L2960Cert.wq i).toQ ≤ (L2960W i).toQ := rad2W_le _

theorem L2960W_nonneg : ∀ i, 0 ≤ (L2960Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2960Wq i).toQ := by fin_cases i <;> norm_num [L2960Wq, QR.toQ]
  exact h

theorem L2960Shape : L2960Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2960Hlo : ∀ i, ((L2960Lo i).toQ : ℝ) ≤ ((L2960Cq i).toQ : ℝ) := by
  intro i
  have h : (L2960Lo i).toQ ≤ (L2960Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2960Hhi : ∀ i, ((L2960Cq i).toQ : ℝ) ≤ ((L2960Hi i).toQ : ℝ) := by
  intro i
  have h : (L2960Cq i).toQ ≤ (L2960Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2960Hwlo : ∀ i, ((L2960Cq i).toQ : ℝ) - ((L2960Lo i).toQ : ℝ) ≤ ((L2960Wq i).toQ : ℝ) := by
  intro i
  have h : (L2960Cq i).toQ - (L2960Lo i).toQ ≤ (L2960Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2960Hwhi : ∀ i, ((L2960Hi i).toQ : ℝ) - ((L2960Cq i).toQ : ℝ) ≤ ((L2960Wq i).toQ : ℝ) := by
  intro i
  have h : (L2960Hi i).toQ - (L2960Cq i).toQ ≤ (L2960Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2960Ctx : NLCtx L2960Cert :=
  mkCtx L2960Cert L2960Hlo L2960Hhi L2960Hwlo L2960Hwhi

/-- **The packed terminal accepts `L2960`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2960Term : pCheckTerm L2960W L2960Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2960TermPos : ∀ x ∈ L2960Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2960Ctx) L2960W_le L2960W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2960Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2960Shape pshapes_len)
    L2960Shape hpos hfoldPS L2960Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2960Bank {x : Fin 6 → ℝ} (hx : x ∈ L2960Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2960TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2961 -/

def L2961Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2961Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2961Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2961Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2961Cert : NLICert6 := mkRad2Cert L2961Lo L2961Hi L2961Cq L2961Wq

def L2961W : Fin 6 → PInt := rad2W L2961Cert

theorem L2961W_le : ∀ i, (L2961Cert.wq i).toQ ≤ (L2961W i).toQ := rad2W_le _

theorem L2961W_nonneg : ∀ i, 0 ≤ (L2961Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2961Wq i).toQ := by fin_cases i <;> norm_num [L2961Wq, QR.toQ]
  exact h

theorem L2961Shape : L2961Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2961Hlo : ∀ i, ((L2961Lo i).toQ : ℝ) ≤ ((L2961Cq i).toQ : ℝ) := by
  intro i
  have h : (L2961Lo i).toQ ≤ (L2961Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2961Hhi : ∀ i, ((L2961Cq i).toQ : ℝ) ≤ ((L2961Hi i).toQ : ℝ) := by
  intro i
  have h : (L2961Cq i).toQ ≤ (L2961Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2961Hwlo : ∀ i, ((L2961Cq i).toQ : ℝ) - ((L2961Lo i).toQ : ℝ) ≤ ((L2961Wq i).toQ : ℝ) := by
  intro i
  have h : (L2961Cq i).toQ - (L2961Lo i).toQ ≤ (L2961Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2961Hwhi : ∀ i, ((L2961Hi i).toQ : ℝ) - ((L2961Cq i).toQ : ℝ) ≤ ((L2961Wq i).toQ : ℝ) := by
  intro i
  have h : (L2961Hi i).toQ - (L2961Cq i).toQ ≤ (L2961Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2961Ctx : NLCtx L2961Cert :=
  mkCtx L2961Cert L2961Hlo L2961Hhi L2961Hwlo L2961Hwhi

/-- **The packed terminal accepts `L2961`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2961Term : pCheckTerm L2961W L2961Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2961TermPos : ∀ x ∈ L2961Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2961Ctx) L2961W_le L2961W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2961Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2961Shape pshapes_len)
    L2961Shape hpos hfoldPS L2961Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2961Bank {x : Fin 6 → ℝ} (hx : x ∈ L2961Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2961TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2962 -/

def L2962Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2962Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2962Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2962Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2962Cert : NLICert6 := mkRad2Cert L2962Lo L2962Hi L2962Cq L2962Wq

def L2962W : Fin 6 → PInt := rad2W L2962Cert

theorem L2962W_le : ∀ i, (L2962Cert.wq i).toQ ≤ (L2962W i).toQ := rad2W_le _

theorem L2962W_nonneg : ∀ i, 0 ≤ (L2962Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2962Wq i).toQ := by fin_cases i <;> norm_num [L2962Wq, QR.toQ]
  exact h

theorem L2962Shape : L2962Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2962Hlo : ∀ i, ((L2962Lo i).toQ : ℝ) ≤ ((L2962Cq i).toQ : ℝ) := by
  intro i
  have h : (L2962Lo i).toQ ≤ (L2962Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2962Hhi : ∀ i, ((L2962Cq i).toQ : ℝ) ≤ ((L2962Hi i).toQ : ℝ) := by
  intro i
  have h : (L2962Cq i).toQ ≤ (L2962Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2962Hwlo : ∀ i, ((L2962Cq i).toQ : ℝ) - ((L2962Lo i).toQ : ℝ) ≤ ((L2962Wq i).toQ : ℝ) := by
  intro i
  have h : (L2962Cq i).toQ - (L2962Lo i).toQ ≤ (L2962Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2962Hwhi : ∀ i, ((L2962Hi i).toQ : ℝ) - ((L2962Cq i).toQ : ℝ) ≤ ((L2962Wq i).toQ : ℝ) := by
  intro i
  have h : (L2962Hi i).toQ - (L2962Cq i).toQ ≤ (L2962Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2962Ctx : NLCtx L2962Cert :=
  mkCtx L2962Cert L2962Hlo L2962Hhi L2962Hwlo L2962Hwhi

/-- **The packed terminal accepts `L2962`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2962Term : pCheckTerm L2962W L2962Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2962TermPos : ∀ x ∈ L2962Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2962Ctx) L2962W_le L2962W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2962Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2962Shape pshapes_len)
    L2962Shape hpos hfoldPS L2962Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2962Bank {x : Fin 6 → ℝ} (hx : x ∈ L2962Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2962TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2963 -/

def L2963Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2963Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2963Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2963Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2963Cert : NLICert6 := mkRad2Cert L2963Lo L2963Hi L2963Cq L2963Wq

def L2963W : Fin 6 → PInt := rad2W L2963Cert

theorem L2963W_le : ∀ i, (L2963Cert.wq i).toQ ≤ (L2963W i).toQ := rad2W_le _

theorem L2963W_nonneg : ∀ i, 0 ≤ (L2963Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2963Wq i).toQ := by fin_cases i <;> norm_num [L2963Wq, QR.toQ]
  exact h

theorem L2963Shape : L2963Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2963Hlo : ∀ i, ((L2963Lo i).toQ : ℝ) ≤ ((L2963Cq i).toQ : ℝ) := by
  intro i
  have h : (L2963Lo i).toQ ≤ (L2963Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2963Hhi : ∀ i, ((L2963Cq i).toQ : ℝ) ≤ ((L2963Hi i).toQ : ℝ) := by
  intro i
  have h : (L2963Cq i).toQ ≤ (L2963Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2963Hwlo : ∀ i, ((L2963Cq i).toQ : ℝ) - ((L2963Lo i).toQ : ℝ) ≤ ((L2963Wq i).toQ : ℝ) := by
  intro i
  have h : (L2963Cq i).toQ - (L2963Lo i).toQ ≤ (L2963Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2963Hwhi : ∀ i, ((L2963Hi i).toQ : ℝ) - ((L2963Cq i).toQ : ℝ) ≤ ((L2963Wq i).toQ : ℝ) := by
  intro i
  have h : (L2963Hi i).toQ - (L2963Cq i).toQ ≤ (L2963Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2963Ctx : NLCtx L2963Cert :=
  mkCtx L2963Cert L2963Hlo L2963Hhi L2963Hwlo L2963Hwhi

/-- **The packed terminal accepts `L2963`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2963Term : pCheckTerm L2963W L2963Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2963TermPos : ∀ x ∈ L2963Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2963Ctx) L2963W_le L2963W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2963Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2963Shape pshapes_len)
    L2963Shape hpos hfoldPS L2963Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2963Bank {x : Fin 6 → ℝ} (hx : x ∈ L2963Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2963TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2964 -/

def L2964Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2964Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2964Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2964Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2964Cert : NLICert6 := mkRad2Cert L2964Lo L2964Hi L2964Cq L2964Wq

def L2964W : Fin 6 → PInt := rad2W L2964Cert

theorem L2964W_le : ∀ i, (L2964Cert.wq i).toQ ≤ (L2964W i).toQ := rad2W_le _

theorem L2964W_nonneg : ∀ i, 0 ≤ (L2964Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2964Wq i).toQ := by fin_cases i <;> norm_num [L2964Wq, QR.toQ]
  exact h

theorem L2964Shape : L2964Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2964Hlo : ∀ i, ((L2964Lo i).toQ : ℝ) ≤ ((L2964Cq i).toQ : ℝ) := by
  intro i
  have h : (L2964Lo i).toQ ≤ (L2964Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2964Hhi : ∀ i, ((L2964Cq i).toQ : ℝ) ≤ ((L2964Hi i).toQ : ℝ) := by
  intro i
  have h : (L2964Cq i).toQ ≤ (L2964Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2964Hwlo : ∀ i, ((L2964Cq i).toQ : ℝ) - ((L2964Lo i).toQ : ℝ) ≤ ((L2964Wq i).toQ : ℝ) := by
  intro i
  have h : (L2964Cq i).toQ - (L2964Lo i).toQ ≤ (L2964Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2964Hwhi : ∀ i, ((L2964Hi i).toQ : ℝ) - ((L2964Cq i).toQ : ℝ) ≤ ((L2964Wq i).toQ : ℝ) := by
  intro i
  have h : (L2964Hi i).toQ - (L2964Cq i).toQ ≤ (L2964Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2964Ctx : NLCtx L2964Cert :=
  mkCtx L2964Cert L2964Hlo L2964Hhi L2964Hwlo L2964Hwhi

/-- **The packed terminal accepts `L2964`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2964Term : pCheckTerm L2964W L2964Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2964TermPos : ∀ x ∈ L2964Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2964Ctx) L2964W_le L2964W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2964Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2964Shape pshapes_len)
    L2964Shape hpos hfoldPS L2964Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2964Bank {x : Fin 6 → ℝ} (hx : x ∈ L2964Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2964TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2965 -/

def L2965Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2965Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2965Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2965Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2965Cert : NLICert6 := mkRad2Cert L2965Lo L2965Hi L2965Cq L2965Wq

def L2965W : Fin 6 → PInt := rad2W L2965Cert

theorem L2965W_le : ∀ i, (L2965Cert.wq i).toQ ≤ (L2965W i).toQ := rad2W_le _

theorem L2965W_nonneg : ∀ i, 0 ≤ (L2965Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2965Wq i).toQ := by fin_cases i <;> norm_num [L2965Wq, QR.toQ]
  exact h

theorem L2965Shape : L2965Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2965Hlo : ∀ i, ((L2965Lo i).toQ : ℝ) ≤ ((L2965Cq i).toQ : ℝ) := by
  intro i
  have h : (L2965Lo i).toQ ≤ (L2965Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2965Hhi : ∀ i, ((L2965Cq i).toQ : ℝ) ≤ ((L2965Hi i).toQ : ℝ) := by
  intro i
  have h : (L2965Cq i).toQ ≤ (L2965Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2965Hwlo : ∀ i, ((L2965Cq i).toQ : ℝ) - ((L2965Lo i).toQ : ℝ) ≤ ((L2965Wq i).toQ : ℝ) := by
  intro i
  have h : (L2965Cq i).toQ - (L2965Lo i).toQ ≤ (L2965Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2965Hwhi : ∀ i, ((L2965Hi i).toQ : ℝ) - ((L2965Cq i).toQ : ℝ) ≤ ((L2965Wq i).toQ : ℝ) := by
  intro i
  have h : (L2965Hi i).toQ - (L2965Cq i).toQ ≤ (L2965Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2965Ctx : NLCtx L2965Cert :=
  mkCtx L2965Cert L2965Hlo L2965Hhi L2965Hwlo L2965Hwhi

/-- **The packed terminal accepts `L2965`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2965Term : pCheckTerm L2965W L2965Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2965TermPos : ∀ x ∈ L2965Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2965Ctx) L2965W_le L2965W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2965Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2965Shape pshapes_len)
    L2965Shape hpos hfoldPS L2965Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2965Bank {x : Fin 6 → ℝ} (hx : x ∈ L2965Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2965TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2966 -/

def L2966Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2966Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2966Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2966Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2966Cert : NLICert6 := mkRad2Cert L2966Lo L2966Hi L2966Cq L2966Wq

def L2966W : Fin 6 → PInt := rad2W L2966Cert

theorem L2966W_le : ∀ i, (L2966Cert.wq i).toQ ≤ (L2966W i).toQ := rad2W_le _

theorem L2966W_nonneg : ∀ i, 0 ≤ (L2966Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2966Wq i).toQ := by fin_cases i <;> norm_num [L2966Wq, QR.toQ]
  exact h

theorem L2966Shape : L2966Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2966Hlo : ∀ i, ((L2966Lo i).toQ : ℝ) ≤ ((L2966Cq i).toQ : ℝ) := by
  intro i
  have h : (L2966Lo i).toQ ≤ (L2966Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2966Hhi : ∀ i, ((L2966Cq i).toQ : ℝ) ≤ ((L2966Hi i).toQ : ℝ) := by
  intro i
  have h : (L2966Cq i).toQ ≤ (L2966Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2966Hwlo : ∀ i, ((L2966Cq i).toQ : ℝ) - ((L2966Lo i).toQ : ℝ) ≤ ((L2966Wq i).toQ : ℝ) := by
  intro i
  have h : (L2966Cq i).toQ - (L2966Lo i).toQ ≤ (L2966Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2966Hwhi : ∀ i, ((L2966Hi i).toQ : ℝ) - ((L2966Cq i).toQ : ℝ) ≤ ((L2966Wq i).toQ : ℝ) := by
  intro i
  have h : (L2966Hi i).toQ - (L2966Cq i).toQ ≤ (L2966Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2966Ctx : NLCtx L2966Cert :=
  mkCtx L2966Cert L2966Hlo L2966Hhi L2966Hwlo L2966Hwhi

/-- **The packed terminal accepts `L2966`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2966Term : pCheckTerm L2966W L2966Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2966TermPos : ∀ x ∈ L2966Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2966Ctx) L2966W_le L2966W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2966Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2966Shape pshapes_len)
    L2966Shape hpos hfoldPS L2966Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2966Bank {x : Fin 6 → ℝ} (hx : x ∈ L2966Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2966TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2967 -/

def L2967Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2967Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2967Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2967Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2967Cert : NLICert6 := mkRad2Cert L2967Lo L2967Hi L2967Cq L2967Wq

def L2967W : Fin 6 → PInt := rad2W L2967Cert

theorem L2967W_le : ∀ i, (L2967Cert.wq i).toQ ≤ (L2967W i).toQ := rad2W_le _

theorem L2967W_nonneg : ∀ i, 0 ≤ (L2967Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2967Wq i).toQ := by fin_cases i <;> norm_num [L2967Wq, QR.toQ]
  exact h

theorem L2967Shape : L2967Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2967Hlo : ∀ i, ((L2967Lo i).toQ : ℝ) ≤ ((L2967Cq i).toQ : ℝ) := by
  intro i
  have h : (L2967Lo i).toQ ≤ (L2967Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2967Hhi : ∀ i, ((L2967Cq i).toQ : ℝ) ≤ ((L2967Hi i).toQ : ℝ) := by
  intro i
  have h : (L2967Cq i).toQ ≤ (L2967Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2967Hwlo : ∀ i, ((L2967Cq i).toQ : ℝ) - ((L2967Lo i).toQ : ℝ) ≤ ((L2967Wq i).toQ : ℝ) := by
  intro i
  have h : (L2967Cq i).toQ - (L2967Lo i).toQ ≤ (L2967Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2967Hwhi : ∀ i, ((L2967Hi i).toQ : ℝ) - ((L2967Cq i).toQ : ℝ) ≤ ((L2967Wq i).toQ : ℝ) := by
  intro i
  have h : (L2967Hi i).toQ - (L2967Cq i).toQ ≤ (L2967Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2967Ctx : NLCtx L2967Cert :=
  mkCtx L2967Cert L2967Hlo L2967Hhi L2967Hwlo L2967Hwhi

/-- **The packed terminal accepts `L2967`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2967Term : pCheckTerm L2967W L2967Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2967TermPos : ∀ x ∈ L2967Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2967Ctx) L2967W_le L2967W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2967Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2967Shape pshapes_len)
    L2967Shape hpos hfoldPS L2967Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2967Bank {x : Fin 6 → ℝ} (hx : x ∈ L2967Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2967TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2968 -/

def L2968Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2968Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2968Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2968Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2968Cert : NLICert6 := mkRad2Cert L2968Lo L2968Hi L2968Cq L2968Wq

def L2968W : Fin 6 → PInt := rad2W L2968Cert

theorem L2968W_le : ∀ i, (L2968Cert.wq i).toQ ≤ (L2968W i).toQ := rad2W_le _

theorem L2968W_nonneg : ∀ i, 0 ≤ (L2968Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2968Wq i).toQ := by fin_cases i <;> norm_num [L2968Wq, QR.toQ]
  exact h

theorem L2968Shape : L2968Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2968Hlo : ∀ i, ((L2968Lo i).toQ : ℝ) ≤ ((L2968Cq i).toQ : ℝ) := by
  intro i
  have h : (L2968Lo i).toQ ≤ (L2968Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2968Hhi : ∀ i, ((L2968Cq i).toQ : ℝ) ≤ ((L2968Hi i).toQ : ℝ) := by
  intro i
  have h : (L2968Cq i).toQ ≤ (L2968Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2968Hwlo : ∀ i, ((L2968Cq i).toQ : ℝ) - ((L2968Lo i).toQ : ℝ) ≤ ((L2968Wq i).toQ : ℝ) := by
  intro i
  have h : (L2968Cq i).toQ - (L2968Lo i).toQ ≤ (L2968Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2968Hwhi : ∀ i, ((L2968Hi i).toQ : ℝ) - ((L2968Cq i).toQ : ℝ) ≤ ((L2968Wq i).toQ : ℝ) := by
  intro i
  have h : (L2968Hi i).toQ - (L2968Cq i).toQ ≤ (L2968Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2968Ctx : NLCtx L2968Cert :=
  mkCtx L2968Cert L2968Hlo L2968Hhi L2968Hwlo L2968Hwhi

/-- **The packed terminal accepts `L2968`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2968Term : pCheckTerm L2968W L2968Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2968TermPos : ∀ x ∈ L2968Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2968Ctx) L2968W_le L2968W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2968Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2968Shape pshapes_len)
    L2968Shape hpos hfoldPS L2968Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2968Bank {x : Fin 6 → ℝ} (hx : x ∈ L2968Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2968TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2969 -/

def L2969Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2969Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2969Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2969Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2969Cert : NLICert6 := mkRad2Cert L2969Lo L2969Hi L2969Cq L2969Wq

def L2969W : Fin 6 → PInt := rad2W L2969Cert

theorem L2969W_le : ∀ i, (L2969Cert.wq i).toQ ≤ (L2969W i).toQ := rad2W_le _

theorem L2969W_nonneg : ∀ i, 0 ≤ (L2969Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2969Wq i).toQ := by fin_cases i <;> norm_num [L2969Wq, QR.toQ]
  exact h

theorem L2969Shape : L2969Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2969Hlo : ∀ i, ((L2969Lo i).toQ : ℝ) ≤ ((L2969Cq i).toQ : ℝ) := by
  intro i
  have h : (L2969Lo i).toQ ≤ (L2969Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2969Hhi : ∀ i, ((L2969Cq i).toQ : ℝ) ≤ ((L2969Hi i).toQ : ℝ) := by
  intro i
  have h : (L2969Cq i).toQ ≤ (L2969Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2969Hwlo : ∀ i, ((L2969Cq i).toQ : ℝ) - ((L2969Lo i).toQ : ℝ) ≤ ((L2969Wq i).toQ : ℝ) := by
  intro i
  have h : (L2969Cq i).toQ - (L2969Lo i).toQ ≤ (L2969Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2969Hwhi : ∀ i, ((L2969Hi i).toQ : ℝ) - ((L2969Cq i).toQ : ℝ) ≤ ((L2969Wq i).toQ : ℝ) := by
  intro i
  have h : (L2969Hi i).toQ - (L2969Cq i).toQ ≤ (L2969Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2969Ctx : NLCtx L2969Cert :=
  mkCtx L2969Cert L2969Hlo L2969Hhi L2969Hwlo L2969Hwhi

/-- **The packed terminal accepts `L2969`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2969Term : pCheckTerm L2969W L2969Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2969TermPos : ∀ x ∈ L2969Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2969Ctx) L2969W_le L2969W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2969Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2969Shape pshapes_len)
    L2969Shape hpos hfoldPS L2969Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2969Bank {x : Fin 6 → ℝ} (hx : x ∈ L2969Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2969TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2970 -/

def L2970Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2970Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2970Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2970Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2970Cert : NLICert6 := mkRad2Cert L2970Lo L2970Hi L2970Cq L2970Wq

def L2970W : Fin 6 → PInt := rad2W L2970Cert

theorem L2970W_le : ∀ i, (L2970Cert.wq i).toQ ≤ (L2970W i).toQ := rad2W_le _

theorem L2970W_nonneg : ∀ i, 0 ≤ (L2970Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2970Wq i).toQ := by fin_cases i <;> norm_num [L2970Wq, QR.toQ]
  exact h

theorem L2970Shape : L2970Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2970Hlo : ∀ i, ((L2970Lo i).toQ : ℝ) ≤ ((L2970Cq i).toQ : ℝ) := by
  intro i
  have h : (L2970Lo i).toQ ≤ (L2970Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2970Hhi : ∀ i, ((L2970Cq i).toQ : ℝ) ≤ ((L2970Hi i).toQ : ℝ) := by
  intro i
  have h : (L2970Cq i).toQ ≤ (L2970Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2970Hwlo : ∀ i, ((L2970Cq i).toQ : ℝ) - ((L2970Lo i).toQ : ℝ) ≤ ((L2970Wq i).toQ : ℝ) := by
  intro i
  have h : (L2970Cq i).toQ - (L2970Lo i).toQ ≤ (L2970Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2970Hwhi : ∀ i, ((L2970Hi i).toQ : ℝ) - ((L2970Cq i).toQ : ℝ) ≤ ((L2970Wq i).toQ : ℝ) := by
  intro i
  have h : (L2970Hi i).toQ - (L2970Cq i).toQ ≤ (L2970Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2970Ctx : NLCtx L2970Cert :=
  mkCtx L2970Cert L2970Hlo L2970Hhi L2970Hwlo L2970Hwhi

/-- **The packed terminal accepts `L2970`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2970Term : pCheckTerm L2970W L2970Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2970TermPos : ∀ x ∈ L2970Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2970Ctx) L2970W_le L2970W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2970Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2970Shape pshapes_len)
    L2970Shape hpos hfoldPS L2970Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2970Bank {x : Fin 6 → ℝ} (hx : x ∈ L2970Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2970TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2971 -/

def L2971Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2971Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2971Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2971Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2971Cert : NLICert6 := mkRad2Cert L2971Lo L2971Hi L2971Cq L2971Wq

def L2971W : Fin 6 → PInt := rad2W L2971Cert

theorem L2971W_le : ∀ i, (L2971Cert.wq i).toQ ≤ (L2971W i).toQ := rad2W_le _

theorem L2971W_nonneg : ∀ i, 0 ≤ (L2971Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2971Wq i).toQ := by fin_cases i <;> norm_num [L2971Wq, QR.toQ]
  exact h

theorem L2971Shape : L2971Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2971Hlo : ∀ i, ((L2971Lo i).toQ : ℝ) ≤ ((L2971Cq i).toQ : ℝ) := by
  intro i
  have h : (L2971Lo i).toQ ≤ (L2971Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2971Hhi : ∀ i, ((L2971Cq i).toQ : ℝ) ≤ ((L2971Hi i).toQ : ℝ) := by
  intro i
  have h : (L2971Cq i).toQ ≤ (L2971Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2971Hwlo : ∀ i, ((L2971Cq i).toQ : ℝ) - ((L2971Lo i).toQ : ℝ) ≤ ((L2971Wq i).toQ : ℝ) := by
  intro i
  have h : (L2971Cq i).toQ - (L2971Lo i).toQ ≤ (L2971Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2971Hwhi : ∀ i, ((L2971Hi i).toQ : ℝ) - ((L2971Cq i).toQ : ℝ) ≤ ((L2971Wq i).toQ : ℝ) := by
  intro i
  have h : (L2971Hi i).toQ - (L2971Cq i).toQ ≤ (L2971Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2971Ctx : NLCtx L2971Cert :=
  mkCtx L2971Cert L2971Hlo L2971Hhi L2971Hwlo L2971Hwhi

/-- **The packed terminal accepts `L2971`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2971Term : pCheckTerm L2971W L2971Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2971TermPos : ∀ x ∈ L2971Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2971Ctx) L2971W_le L2971W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2971Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2971Shape pshapes_len)
    L2971Shape hpos hfoldPS L2971Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2971Bank {x : Fin 6 → ℝ} (hx : x ∈ L2971Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2971TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2972 -/

def L2972Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2972Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2972Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2972Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2972Cert : NLICert6 := mkRad2Cert L2972Lo L2972Hi L2972Cq L2972Wq

def L2972W : Fin 6 → PInt := rad2W L2972Cert

theorem L2972W_le : ∀ i, (L2972Cert.wq i).toQ ≤ (L2972W i).toQ := rad2W_le _

theorem L2972W_nonneg : ∀ i, 0 ≤ (L2972Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2972Wq i).toQ := by fin_cases i <;> norm_num [L2972Wq, QR.toQ]
  exact h

theorem L2972Shape : L2972Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2972Hlo : ∀ i, ((L2972Lo i).toQ : ℝ) ≤ ((L2972Cq i).toQ : ℝ) := by
  intro i
  have h : (L2972Lo i).toQ ≤ (L2972Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2972Hhi : ∀ i, ((L2972Cq i).toQ : ℝ) ≤ ((L2972Hi i).toQ : ℝ) := by
  intro i
  have h : (L2972Cq i).toQ ≤ (L2972Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2972Hwlo : ∀ i, ((L2972Cq i).toQ : ℝ) - ((L2972Lo i).toQ : ℝ) ≤ ((L2972Wq i).toQ : ℝ) := by
  intro i
  have h : (L2972Cq i).toQ - (L2972Lo i).toQ ≤ (L2972Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2972Hwhi : ∀ i, ((L2972Hi i).toQ : ℝ) - ((L2972Cq i).toQ : ℝ) ≤ ((L2972Wq i).toQ : ℝ) := by
  intro i
  have h : (L2972Hi i).toQ - (L2972Cq i).toQ ≤ (L2972Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2972Ctx : NLCtx L2972Cert :=
  mkCtx L2972Cert L2972Hlo L2972Hhi L2972Hwlo L2972Hwhi

/-- **The packed terminal accepts `L2972`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2972Term : pCheckTerm L2972W L2972Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2972TermPos : ∀ x ∈ L2972Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2972Ctx) L2972W_le L2972W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2972Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2972Shape pshapes_len)
    L2972Shape hpos hfoldPS L2972Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2972Bank {x : Fin 6 → ℝ} (hx : x ∈ L2972Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2972TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2973 -/

def L2973Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2973Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2973Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2973Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2973Cert : NLICert6 := mkRad2Cert L2973Lo L2973Hi L2973Cq L2973Wq

def L2973W : Fin 6 → PInt := rad2W L2973Cert

theorem L2973W_le : ∀ i, (L2973Cert.wq i).toQ ≤ (L2973W i).toQ := rad2W_le _

theorem L2973W_nonneg : ∀ i, 0 ≤ (L2973Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2973Wq i).toQ := by fin_cases i <;> norm_num [L2973Wq, QR.toQ]
  exact h

theorem L2973Shape : L2973Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2973Hlo : ∀ i, ((L2973Lo i).toQ : ℝ) ≤ ((L2973Cq i).toQ : ℝ) := by
  intro i
  have h : (L2973Lo i).toQ ≤ (L2973Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2973Hhi : ∀ i, ((L2973Cq i).toQ : ℝ) ≤ ((L2973Hi i).toQ : ℝ) := by
  intro i
  have h : (L2973Cq i).toQ ≤ (L2973Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2973Hwlo : ∀ i, ((L2973Cq i).toQ : ℝ) - ((L2973Lo i).toQ : ℝ) ≤ ((L2973Wq i).toQ : ℝ) := by
  intro i
  have h : (L2973Cq i).toQ - (L2973Lo i).toQ ≤ (L2973Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2973Hwhi : ∀ i, ((L2973Hi i).toQ : ℝ) - ((L2973Cq i).toQ : ℝ) ≤ ((L2973Wq i).toQ : ℝ) := by
  intro i
  have h : (L2973Hi i).toQ - (L2973Cq i).toQ ≤ (L2973Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2973Ctx : NLCtx L2973Cert :=
  mkCtx L2973Cert L2973Hlo L2973Hhi L2973Hwlo L2973Hwhi

/-- **The packed terminal accepts `L2973`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2973Term : pCheckTerm L2973W L2973Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2973TermPos : ∀ x ∈ L2973Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2973Ctx) L2973W_le L2973W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2973Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2973Shape pshapes_len)
    L2973Shape hpos hfoldPS L2973Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2973Bank {x : Fin 6 → ℝ} (hx : x ∈ L2973Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2973TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2974 -/

def L2974Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2974Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2974Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2974Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2974Cert : NLICert6 := mkRad2Cert L2974Lo L2974Hi L2974Cq L2974Wq

def L2974W : Fin 6 → PInt := rad2W L2974Cert

theorem L2974W_le : ∀ i, (L2974Cert.wq i).toQ ≤ (L2974W i).toQ := rad2W_le _

theorem L2974W_nonneg : ∀ i, 0 ≤ (L2974Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2974Wq i).toQ := by fin_cases i <;> norm_num [L2974Wq, QR.toQ]
  exact h

theorem L2974Shape : L2974Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2974Hlo : ∀ i, ((L2974Lo i).toQ : ℝ) ≤ ((L2974Cq i).toQ : ℝ) := by
  intro i
  have h : (L2974Lo i).toQ ≤ (L2974Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2974Hhi : ∀ i, ((L2974Cq i).toQ : ℝ) ≤ ((L2974Hi i).toQ : ℝ) := by
  intro i
  have h : (L2974Cq i).toQ ≤ (L2974Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2974Hwlo : ∀ i, ((L2974Cq i).toQ : ℝ) - ((L2974Lo i).toQ : ℝ) ≤ ((L2974Wq i).toQ : ℝ) := by
  intro i
  have h : (L2974Cq i).toQ - (L2974Lo i).toQ ≤ (L2974Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2974Hwhi : ∀ i, ((L2974Hi i).toQ : ℝ) - ((L2974Cq i).toQ : ℝ) ≤ ((L2974Wq i).toQ : ℝ) := by
  intro i
  have h : (L2974Hi i).toQ - (L2974Cq i).toQ ≤ (L2974Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2974Ctx : NLCtx L2974Cert :=
  mkCtx L2974Cert L2974Hlo L2974Hhi L2974Hwlo L2974Hwhi

/-- **The packed terminal accepts `L2974`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2974Term : pCheckTerm L2974W L2974Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2974TermPos : ∀ x ∈ L2974Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2974Ctx) L2974W_le L2974W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2974Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2974Shape pshapes_len)
    L2974Shape hpos hfoldPS L2974Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2974Bank {x : Fin 6 → ℝ} (hx : x ∈ L2974Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2974TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2975 -/

def L2975Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2975Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2975Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2975Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2975Cert : NLICert6 := mkRad2Cert L2975Lo L2975Hi L2975Cq L2975Wq

def L2975W : Fin 6 → PInt := rad2W L2975Cert

theorem L2975W_le : ∀ i, (L2975Cert.wq i).toQ ≤ (L2975W i).toQ := rad2W_le _

theorem L2975W_nonneg : ∀ i, 0 ≤ (L2975Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2975Wq i).toQ := by fin_cases i <;> norm_num [L2975Wq, QR.toQ]
  exact h

theorem L2975Shape : L2975Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2975Hlo : ∀ i, ((L2975Lo i).toQ : ℝ) ≤ ((L2975Cq i).toQ : ℝ) := by
  intro i
  have h : (L2975Lo i).toQ ≤ (L2975Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2975Hhi : ∀ i, ((L2975Cq i).toQ : ℝ) ≤ ((L2975Hi i).toQ : ℝ) := by
  intro i
  have h : (L2975Cq i).toQ ≤ (L2975Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2975Hwlo : ∀ i, ((L2975Cq i).toQ : ℝ) - ((L2975Lo i).toQ : ℝ) ≤ ((L2975Wq i).toQ : ℝ) := by
  intro i
  have h : (L2975Cq i).toQ - (L2975Lo i).toQ ≤ (L2975Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2975Hwhi : ∀ i, ((L2975Hi i).toQ : ℝ) - ((L2975Cq i).toQ : ℝ) ≤ ((L2975Wq i).toQ : ℝ) := by
  intro i
  have h : (L2975Hi i).toQ - (L2975Cq i).toQ ≤ (L2975Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2975Ctx : NLCtx L2975Cert :=
  mkCtx L2975Cert L2975Hlo L2975Hhi L2975Hwlo L2975Hwhi

/-- **The packed terminal accepts `L2975`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2975Term : pCheckTerm L2975W L2975Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2975TermPos : ∀ x ∈ L2975Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2975Ctx) L2975W_le L2975W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2975Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2975Shape pshapes_len)
    L2975Shape hpos hfoldPS L2975Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2975Bank {x : Fin 6 → ℝ} (hx : x ∈ L2975Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2975TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
