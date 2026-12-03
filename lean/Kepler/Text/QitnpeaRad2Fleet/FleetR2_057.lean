/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_057 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0912 -/

def L0912Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0912Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0912Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(41289 : Int), 15999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0912Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0912Cert : NLICert6 := mkRad2Cert L0912Lo L0912Hi L0912Cq L0912Wq

def L0912W : Fin 6 → PInt := rad2W L0912Cert

theorem L0912W_le : ∀ i, (L0912Cert.wq i).toQ ≤ (L0912W i).toQ := rad2W_le _

theorem L0912W_nonneg : ∀ i, 0 ≤ (L0912Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0912Wq i).toQ := by fin_cases i <;> norm_num [L0912Wq, QR.toQ]
  exact h

theorem L0912Shape : L0912Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0912Hlo : ∀ i, ((L0912Lo i).toQ : ℝ) ≤ ((L0912Cq i).toQ : ℝ) := by
  intro i
  have h : (L0912Lo i).toQ ≤ (L0912Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0912Hhi : ∀ i, ((L0912Cq i).toQ : ℝ) ≤ ((L0912Hi i).toQ : ℝ) := by
  intro i
  have h : (L0912Cq i).toQ ≤ (L0912Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0912Hwlo : ∀ i, ((L0912Cq i).toQ : ℝ) - ((L0912Lo i).toQ : ℝ) ≤ ((L0912Wq i).toQ : ℝ) := by
  intro i
  have h : (L0912Cq i).toQ - (L0912Lo i).toQ ≤ (L0912Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0912Hwhi : ∀ i, ((L0912Hi i).toQ : ℝ) - ((L0912Cq i).toQ : ℝ) ≤ ((L0912Wq i).toQ : ℝ) := by
  intro i
  have h : (L0912Hi i).toQ - (L0912Cq i).toQ ≤ (L0912Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0912Ctx : NLCtx L0912Cert :=
  mkCtx L0912Cert L0912Hlo L0912Hhi L0912Hwlo L0912Hwhi

/-- **The packed terminal accepts `L0912`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0912Term : pCheckTerm L0912W L0912Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0912TermPos : ∀ x ∈ L0912Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0912Ctx) L0912W_le L0912W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0912Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0912Shape pshapes_len)
    L0912Shape hpos hfoldPS L0912Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0912Bank {x : Fin 6 → ℝ} (hx : x ∈ L0912Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0912TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0913 -/

def L0913Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0913Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0913Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(41289 : Int), 15999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0913Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0913Cert : NLICert6 := mkRad2Cert L0913Lo L0913Hi L0913Cq L0913Wq

def L0913W : Fin 6 → PInt := rad2W L0913Cert

theorem L0913W_le : ∀ i, (L0913Cert.wq i).toQ ≤ (L0913W i).toQ := rad2W_le _

theorem L0913W_nonneg : ∀ i, 0 ≤ (L0913Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0913Wq i).toQ := by fin_cases i <;> norm_num [L0913Wq, QR.toQ]
  exact h

theorem L0913Shape : L0913Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0913Hlo : ∀ i, ((L0913Lo i).toQ : ℝ) ≤ ((L0913Cq i).toQ : ℝ) := by
  intro i
  have h : (L0913Lo i).toQ ≤ (L0913Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0913Hhi : ∀ i, ((L0913Cq i).toQ : ℝ) ≤ ((L0913Hi i).toQ : ℝ) := by
  intro i
  have h : (L0913Cq i).toQ ≤ (L0913Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0913Hwlo : ∀ i, ((L0913Cq i).toQ : ℝ) - ((L0913Lo i).toQ : ℝ) ≤ ((L0913Wq i).toQ : ℝ) := by
  intro i
  have h : (L0913Cq i).toQ - (L0913Lo i).toQ ≤ (L0913Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0913Hwhi : ∀ i, ((L0913Hi i).toQ : ℝ) - ((L0913Cq i).toQ : ℝ) ≤ ((L0913Wq i).toQ : ℝ) := by
  intro i
  have h : (L0913Hi i).toQ - (L0913Cq i).toQ ≤ (L0913Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0913Ctx : NLCtx L0913Cert :=
  mkCtx L0913Cert L0913Hlo L0913Hhi L0913Hwlo L0913Hwhi

/-- **The packed terminal accepts `L0913`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0913Term : pCheckTerm L0913W L0913Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0913TermPos : ∀ x ∈ L0913Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0913Ctx) L0913W_le L0913W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0913Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0913Shape pshapes_len)
    L0913Shape hpos hfoldPS L0913Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0913Bank {x : Fin 6 → ℝ} (hx : x ∈ L0913Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0913TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0914 -/

def L0914Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0914Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0914Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(210191 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0914Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0914Cert : NLICert6 := mkRad2Cert L0914Lo L0914Hi L0914Cq L0914Wq

def L0914W : Fin 6 → PInt := rad2W L0914Cert

theorem L0914W_le : ∀ i, (L0914Cert.wq i).toQ ≤ (L0914W i).toQ := rad2W_le _

theorem L0914W_nonneg : ∀ i, 0 ≤ (L0914Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0914Wq i).toQ := by fin_cases i <;> norm_num [L0914Wq, QR.toQ]
  exact h

theorem L0914Shape : L0914Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0914Hlo : ∀ i, ((L0914Lo i).toQ : ℝ) ≤ ((L0914Cq i).toQ : ℝ) := by
  intro i
  have h : (L0914Lo i).toQ ≤ (L0914Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0914Hhi : ∀ i, ((L0914Cq i).toQ : ℝ) ≤ ((L0914Hi i).toQ : ℝ) := by
  intro i
  have h : (L0914Cq i).toQ ≤ (L0914Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0914Hwlo : ∀ i, ((L0914Cq i).toQ : ℝ) - ((L0914Lo i).toQ : ℝ) ≤ ((L0914Wq i).toQ : ℝ) := by
  intro i
  have h : (L0914Cq i).toQ - (L0914Lo i).toQ ≤ (L0914Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0914Hwhi : ∀ i, ((L0914Hi i).toQ : ℝ) - ((L0914Cq i).toQ : ℝ) ≤ ((L0914Wq i).toQ : ℝ) := by
  intro i
  have h : (L0914Hi i).toQ - (L0914Cq i).toQ ≤ (L0914Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0914Ctx : NLCtx L0914Cert :=
  mkCtx L0914Cert L0914Hlo L0914Hhi L0914Hwlo L0914Hwhi

/-- **The packed terminal accepts `L0914`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0914Term : pCheckTerm L0914W L0914Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0914TermPos : ∀ x ∈ L0914Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0914Ctx) L0914W_le L0914W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0914Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0914Shape pshapes_len)
    L0914Shape hpos hfoldPS L0914Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0914Bank {x : Fin 6 → ℝ} (hx : x ∈ L0914Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0914TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0915 -/

def L0915Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0915Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0915Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0915Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0915Cert : NLICert6 := mkRad2Cert L0915Lo L0915Hi L0915Cq L0915Wq

def L0915W : Fin 6 → PInt := rad2W L0915Cert

theorem L0915W_le : ∀ i, (L0915Cert.wq i).toQ ≤ (L0915W i).toQ := rad2W_le _

theorem L0915W_nonneg : ∀ i, 0 ≤ (L0915Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0915Wq i).toQ := by fin_cases i <;> norm_num [L0915Wq, QR.toQ]
  exact h

theorem L0915Shape : L0915Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0915Hlo : ∀ i, ((L0915Lo i).toQ : ℝ) ≤ ((L0915Cq i).toQ : ℝ) := by
  intro i
  have h : (L0915Lo i).toQ ≤ (L0915Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0915Hhi : ∀ i, ((L0915Cq i).toQ : ℝ) ≤ ((L0915Hi i).toQ : ℝ) := by
  intro i
  have h : (L0915Cq i).toQ ≤ (L0915Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0915Hwlo : ∀ i, ((L0915Cq i).toQ : ℝ) - ((L0915Lo i).toQ : ℝ) ≤ ((L0915Wq i).toQ : ℝ) := by
  intro i
  have h : (L0915Cq i).toQ - (L0915Lo i).toQ ≤ (L0915Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0915Hwhi : ∀ i, ((L0915Hi i).toQ : ℝ) - ((L0915Cq i).toQ : ℝ) ≤ ((L0915Wq i).toQ : ℝ) := by
  intro i
  have h : (L0915Hi i).toQ - (L0915Cq i).toQ ≤ (L0915Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0915Ctx : NLCtx L0915Cert :=
  mkCtx L0915Cert L0915Hlo L0915Hhi L0915Hwlo L0915Hwhi

/-- **The packed terminal accepts `L0915`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0915Term : pCheckTerm L0915W L0915Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0915TermPos : ∀ x ∈ L0915Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0915Ctx) L0915W_le L0915W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0915Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0915Shape pshapes_len)
    L0915Shape hpos hfoldPS L0915Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0915Bank {x : Fin 6 → ℝ} (hx : x ∈ L0915Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0915TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0916 -/

def L0916Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0916Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0916Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0916Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0916Cert : NLICert6 := mkRad2Cert L0916Lo L0916Hi L0916Cq L0916Wq

def L0916W : Fin 6 → PInt := rad2W L0916Cert

theorem L0916W_le : ∀ i, (L0916Cert.wq i).toQ ≤ (L0916W i).toQ := rad2W_le _

theorem L0916W_nonneg : ∀ i, 0 ≤ (L0916Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0916Wq i).toQ := by fin_cases i <;> norm_num [L0916Wq, QR.toQ]
  exact h

theorem L0916Shape : L0916Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0916Hlo : ∀ i, ((L0916Lo i).toQ : ℝ) ≤ ((L0916Cq i).toQ : ℝ) := by
  intro i
  have h : (L0916Lo i).toQ ≤ (L0916Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0916Hhi : ∀ i, ((L0916Cq i).toQ : ℝ) ≤ ((L0916Hi i).toQ : ℝ) := by
  intro i
  have h : (L0916Cq i).toQ ≤ (L0916Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0916Hwlo : ∀ i, ((L0916Cq i).toQ : ℝ) - ((L0916Lo i).toQ : ℝ) ≤ ((L0916Wq i).toQ : ℝ) := by
  intro i
  have h : (L0916Cq i).toQ - (L0916Lo i).toQ ≤ (L0916Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0916Hwhi : ∀ i, ((L0916Hi i).toQ : ℝ) - ((L0916Cq i).toQ : ℝ) ≤ ((L0916Wq i).toQ : ℝ) := by
  intro i
  have h : (L0916Hi i).toQ - (L0916Cq i).toQ ≤ (L0916Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0916Ctx : NLCtx L0916Cert :=
  mkCtx L0916Cert L0916Hlo L0916Hhi L0916Hwlo L0916Hwhi

/-- **The packed terminal accepts `L0916`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0916Term : pCheckTerm L0916W L0916Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0916TermPos : ∀ x ∈ L0916Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0916Ctx) L0916W_le L0916W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0916Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0916Shape pshapes_len)
    L0916Shape hpos hfoldPS L0916Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0916Bank {x : Fin 6 → ℝ} (hx : x ∈ L0916Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0916TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0917 -/

def L0917Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0917Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0917Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0917Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0917Cert : NLICert6 := mkRad2Cert L0917Lo L0917Hi L0917Cq L0917Wq

def L0917W : Fin 6 → PInt := rad2W L0917Cert

theorem L0917W_le : ∀ i, (L0917Cert.wq i).toQ ≤ (L0917W i).toQ := rad2W_le _

theorem L0917W_nonneg : ∀ i, 0 ≤ (L0917Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0917Wq i).toQ := by fin_cases i <;> norm_num [L0917Wq, QR.toQ]
  exact h

theorem L0917Shape : L0917Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0917Hlo : ∀ i, ((L0917Lo i).toQ : ℝ) ≤ ((L0917Cq i).toQ : ℝ) := by
  intro i
  have h : (L0917Lo i).toQ ≤ (L0917Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0917Hhi : ∀ i, ((L0917Cq i).toQ : ℝ) ≤ ((L0917Hi i).toQ : ℝ) := by
  intro i
  have h : (L0917Cq i).toQ ≤ (L0917Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0917Hwlo : ∀ i, ((L0917Cq i).toQ : ℝ) - ((L0917Lo i).toQ : ℝ) ≤ ((L0917Wq i).toQ : ℝ) := by
  intro i
  have h : (L0917Cq i).toQ - (L0917Lo i).toQ ≤ (L0917Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0917Hwhi : ∀ i, ((L0917Hi i).toQ : ℝ) - ((L0917Cq i).toQ : ℝ) ≤ ((L0917Wq i).toQ : ℝ) := by
  intro i
  have h : (L0917Hi i).toQ - (L0917Cq i).toQ ≤ (L0917Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0917Ctx : NLCtx L0917Cert :=
  mkCtx L0917Cert L0917Hlo L0917Hhi L0917Hwlo L0917Hwhi

/-- **The packed terminal accepts `L0917`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0917Term : pCheckTerm L0917W L0917Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0917TermPos : ∀ x ∈ L0917Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0917Ctx) L0917W_le L0917W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0917Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0917Shape pshapes_len)
    L0917Shape hpos hfoldPS L0917Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0917Bank {x : Fin 6 → ℝ} (hx : x ∈ L0917Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0917TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0918 -/

def L0918Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0918Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0918Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0918Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0918Cert : NLICert6 := mkRad2Cert L0918Lo L0918Hi L0918Cq L0918Wq

def L0918W : Fin 6 → PInt := rad2W L0918Cert

theorem L0918W_le : ∀ i, (L0918Cert.wq i).toQ ≤ (L0918W i).toQ := rad2W_le _

theorem L0918W_nonneg : ∀ i, 0 ≤ (L0918Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0918Wq i).toQ := by fin_cases i <;> norm_num [L0918Wq, QR.toQ]
  exact h

theorem L0918Shape : L0918Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0918Hlo : ∀ i, ((L0918Lo i).toQ : ℝ) ≤ ((L0918Cq i).toQ : ℝ) := by
  intro i
  have h : (L0918Lo i).toQ ≤ (L0918Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0918Hhi : ∀ i, ((L0918Cq i).toQ : ℝ) ≤ ((L0918Hi i).toQ : ℝ) := by
  intro i
  have h : (L0918Cq i).toQ ≤ (L0918Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0918Hwlo : ∀ i, ((L0918Cq i).toQ : ℝ) - ((L0918Lo i).toQ : ℝ) ≤ ((L0918Wq i).toQ : ℝ) := by
  intro i
  have h : (L0918Cq i).toQ - (L0918Lo i).toQ ≤ (L0918Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0918Hwhi : ∀ i, ((L0918Hi i).toQ : ℝ) - ((L0918Cq i).toQ : ℝ) ≤ ((L0918Wq i).toQ : ℝ) := by
  intro i
  have h : (L0918Hi i).toQ - (L0918Cq i).toQ ≤ (L0918Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0918Ctx : NLCtx L0918Cert :=
  mkCtx L0918Cert L0918Hlo L0918Hhi L0918Hwlo L0918Hwhi

/-- **The packed terminal accepts `L0918`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0918Term : pCheckTerm L0918W L0918Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0918TermPos : ∀ x ∈ L0918Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0918Ctx) L0918W_le L0918W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0918Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0918Shape pshapes_len)
    L0918Shape hpos hfoldPS L0918Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0918Bank {x : Fin 6 → ℝ} (hx : x ∈ L0918Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0918TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0919 -/

def L0919Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0919Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0919Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0919Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0919Cert : NLICert6 := mkRad2Cert L0919Lo L0919Hi L0919Cq L0919Wq

def L0919W : Fin 6 → PInt := rad2W L0919Cert

theorem L0919W_le : ∀ i, (L0919Cert.wq i).toQ ≤ (L0919W i).toQ := rad2W_le _

theorem L0919W_nonneg : ∀ i, 0 ≤ (L0919Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0919Wq i).toQ := by fin_cases i <;> norm_num [L0919Wq, QR.toQ]
  exact h

theorem L0919Shape : L0919Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0919Hlo : ∀ i, ((L0919Lo i).toQ : ℝ) ≤ ((L0919Cq i).toQ : ℝ) := by
  intro i
  have h : (L0919Lo i).toQ ≤ (L0919Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0919Hhi : ∀ i, ((L0919Cq i).toQ : ℝ) ≤ ((L0919Hi i).toQ : ℝ) := by
  intro i
  have h : (L0919Cq i).toQ ≤ (L0919Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0919Hwlo : ∀ i, ((L0919Cq i).toQ : ℝ) - ((L0919Lo i).toQ : ℝ) ≤ ((L0919Wq i).toQ : ℝ) := by
  intro i
  have h : (L0919Cq i).toQ - (L0919Lo i).toQ ≤ (L0919Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0919Hwhi : ∀ i, ((L0919Hi i).toQ : ℝ) - ((L0919Cq i).toQ : ℝ) ≤ ((L0919Wq i).toQ : ℝ) := by
  intro i
  have h : (L0919Hi i).toQ - (L0919Cq i).toQ ≤ (L0919Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0919Ctx : NLCtx L0919Cert :=
  mkCtx L0919Cert L0919Hlo L0919Hhi L0919Hwlo L0919Hwhi

/-- **The packed terminal accepts `L0919`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0919Term : pCheckTerm L0919W L0919Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0919TermPos : ∀ x ∈ L0919Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0919Ctx) L0919W_le L0919W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0919Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0919Shape pshapes_len)
    L0919Shape hpos hfoldPS L0919Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0919Bank {x : Fin 6 → ℝ} (hx : x ∈ L0919Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0919TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0920 -/

def L0920Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0920Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0920Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0920Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0920Cert : NLICert6 := mkRad2Cert L0920Lo L0920Hi L0920Cq L0920Wq

def L0920W : Fin 6 → PInt := rad2W L0920Cert

theorem L0920W_le : ∀ i, (L0920Cert.wq i).toQ ≤ (L0920W i).toQ := rad2W_le _

theorem L0920W_nonneg : ∀ i, 0 ≤ (L0920Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0920Wq i).toQ := by fin_cases i <;> norm_num [L0920Wq, QR.toQ]
  exact h

theorem L0920Shape : L0920Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0920Hlo : ∀ i, ((L0920Lo i).toQ : ℝ) ≤ ((L0920Cq i).toQ : ℝ) := by
  intro i
  have h : (L0920Lo i).toQ ≤ (L0920Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0920Hhi : ∀ i, ((L0920Cq i).toQ : ℝ) ≤ ((L0920Hi i).toQ : ℝ) := by
  intro i
  have h : (L0920Cq i).toQ ≤ (L0920Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0920Hwlo : ∀ i, ((L0920Cq i).toQ : ℝ) - ((L0920Lo i).toQ : ℝ) ≤ ((L0920Wq i).toQ : ℝ) := by
  intro i
  have h : (L0920Cq i).toQ - (L0920Lo i).toQ ≤ (L0920Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0920Hwhi : ∀ i, ((L0920Hi i).toQ : ℝ) - ((L0920Cq i).toQ : ℝ) ≤ ((L0920Wq i).toQ : ℝ) := by
  intro i
  have h : (L0920Hi i).toQ - (L0920Cq i).toQ ≤ (L0920Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0920Ctx : NLCtx L0920Cert :=
  mkCtx L0920Cert L0920Hlo L0920Hhi L0920Hwlo L0920Hwhi

/-- **The packed terminal accepts `L0920`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0920Term : pCheckTerm L0920W L0920Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0920TermPos : ∀ x ∈ L0920Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0920Ctx) L0920W_le L0920W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0920Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0920Shape pshapes_len)
    L0920Shape hpos hfoldPS L0920Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0920Bank {x : Fin 6 → ℝ} (hx : x ∈ L0920Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0920TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0921 -/

def L0921Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0921Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0921Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0921Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0921Cert : NLICert6 := mkRad2Cert L0921Lo L0921Hi L0921Cq L0921Wq

def L0921W : Fin 6 → PInt := rad2W L0921Cert

theorem L0921W_le : ∀ i, (L0921Cert.wq i).toQ ≤ (L0921W i).toQ := rad2W_le _

theorem L0921W_nonneg : ∀ i, 0 ≤ (L0921Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0921Wq i).toQ := by fin_cases i <;> norm_num [L0921Wq, QR.toQ]
  exact h

theorem L0921Shape : L0921Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0921Hlo : ∀ i, ((L0921Lo i).toQ : ℝ) ≤ ((L0921Cq i).toQ : ℝ) := by
  intro i
  have h : (L0921Lo i).toQ ≤ (L0921Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0921Hhi : ∀ i, ((L0921Cq i).toQ : ℝ) ≤ ((L0921Hi i).toQ : ℝ) := by
  intro i
  have h : (L0921Cq i).toQ ≤ (L0921Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0921Hwlo : ∀ i, ((L0921Cq i).toQ : ℝ) - ((L0921Lo i).toQ : ℝ) ≤ ((L0921Wq i).toQ : ℝ) := by
  intro i
  have h : (L0921Cq i).toQ - (L0921Lo i).toQ ≤ (L0921Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0921Hwhi : ∀ i, ((L0921Hi i).toQ : ℝ) - ((L0921Cq i).toQ : ℝ) ≤ ((L0921Wq i).toQ : ℝ) := by
  intro i
  have h : (L0921Hi i).toQ - (L0921Cq i).toQ ≤ (L0921Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0921Ctx : NLCtx L0921Cert :=
  mkCtx L0921Cert L0921Hlo L0921Hhi L0921Hwlo L0921Hwhi

/-- **The packed terminal accepts `L0921`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0921Term : pCheckTerm L0921W L0921Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0921TermPos : ∀ x ∈ L0921Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0921Ctx) L0921W_le L0921W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0921Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0921Shape pshapes_len)
    L0921Shape hpos hfoldPS L0921Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0921Bank {x : Fin 6 → ℝ} (hx : x ∈ L0921Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0921TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0922 -/

def L0922Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0922Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0922Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0922Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0922Cert : NLICert6 := mkRad2Cert L0922Lo L0922Hi L0922Cq L0922Wq

def L0922W : Fin 6 → PInt := rad2W L0922Cert

theorem L0922W_le : ∀ i, (L0922Cert.wq i).toQ ≤ (L0922W i).toQ := rad2W_le _

theorem L0922W_nonneg : ∀ i, 0 ≤ (L0922Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0922Wq i).toQ := by fin_cases i <;> norm_num [L0922Wq, QR.toQ]
  exact h

theorem L0922Shape : L0922Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0922Hlo : ∀ i, ((L0922Lo i).toQ : ℝ) ≤ ((L0922Cq i).toQ : ℝ) := by
  intro i
  have h : (L0922Lo i).toQ ≤ (L0922Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0922Hhi : ∀ i, ((L0922Cq i).toQ : ℝ) ≤ ((L0922Hi i).toQ : ℝ) := by
  intro i
  have h : (L0922Cq i).toQ ≤ (L0922Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0922Hwlo : ∀ i, ((L0922Cq i).toQ : ℝ) - ((L0922Lo i).toQ : ℝ) ≤ ((L0922Wq i).toQ : ℝ) := by
  intro i
  have h : (L0922Cq i).toQ - (L0922Lo i).toQ ≤ (L0922Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0922Hwhi : ∀ i, ((L0922Hi i).toQ : ℝ) - ((L0922Cq i).toQ : ℝ) ≤ ((L0922Wq i).toQ : ℝ) := by
  intro i
  have h : (L0922Hi i).toQ - (L0922Cq i).toQ ≤ (L0922Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0922Ctx : NLCtx L0922Cert :=
  mkCtx L0922Cert L0922Hlo L0922Hhi L0922Hwlo L0922Hwhi

/-- **The packed terminal accepts `L0922`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0922Term : pCheckTerm L0922W L0922Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0922TermPos : ∀ x ∈ L0922Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0922Ctx) L0922W_le L0922W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0922Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0922Shape pshapes_len)
    L0922Shape hpos hfoldPS L0922Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0922Bank {x : Fin 6 → ℝ} (hx : x ∈ L0922Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0922TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0923 -/

def L0923Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0923Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0923Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0923Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0923Cert : NLICert6 := mkRad2Cert L0923Lo L0923Hi L0923Cq L0923Wq

def L0923W : Fin 6 → PInt := rad2W L0923Cert

theorem L0923W_le : ∀ i, (L0923Cert.wq i).toQ ≤ (L0923W i).toQ := rad2W_le _

theorem L0923W_nonneg : ∀ i, 0 ≤ (L0923Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0923Wq i).toQ := by fin_cases i <;> norm_num [L0923Wq, QR.toQ]
  exact h

theorem L0923Shape : L0923Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0923Hlo : ∀ i, ((L0923Lo i).toQ : ℝ) ≤ ((L0923Cq i).toQ : ℝ) := by
  intro i
  have h : (L0923Lo i).toQ ≤ (L0923Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0923Hhi : ∀ i, ((L0923Cq i).toQ : ℝ) ≤ ((L0923Hi i).toQ : ℝ) := by
  intro i
  have h : (L0923Cq i).toQ ≤ (L0923Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0923Hwlo : ∀ i, ((L0923Cq i).toQ : ℝ) - ((L0923Lo i).toQ : ℝ) ≤ ((L0923Wq i).toQ : ℝ) := by
  intro i
  have h : (L0923Cq i).toQ - (L0923Lo i).toQ ≤ (L0923Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0923Hwhi : ∀ i, ((L0923Hi i).toQ : ℝ) - ((L0923Cq i).toQ : ℝ) ≤ ((L0923Wq i).toQ : ℝ) := by
  intro i
  have h : (L0923Hi i).toQ - (L0923Cq i).toQ ≤ (L0923Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0923Ctx : NLCtx L0923Cert :=
  mkCtx L0923Cert L0923Hlo L0923Hhi L0923Hwlo L0923Hwhi

/-- **The packed terminal accepts `L0923`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0923Term : pCheckTerm L0923W L0923Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0923TermPos : ∀ x ∈ L0923Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0923Ctx) L0923W_le L0923W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0923Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0923Shape pshapes_len)
    L0923Shape hpos hfoldPS L0923Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0923Bank {x : Fin 6 → ℝ} (hx : x ∈ L0923Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0923TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0924 -/

def L0924Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0924Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0924Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0924Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0924Cert : NLICert6 := mkRad2Cert L0924Lo L0924Hi L0924Cq L0924Wq

def L0924W : Fin 6 → PInt := rad2W L0924Cert

theorem L0924W_le : ∀ i, (L0924Cert.wq i).toQ ≤ (L0924W i).toQ := rad2W_le _

theorem L0924W_nonneg : ∀ i, 0 ≤ (L0924Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0924Wq i).toQ := by fin_cases i <;> norm_num [L0924Wq, QR.toQ]
  exact h

theorem L0924Shape : L0924Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0924Hlo : ∀ i, ((L0924Lo i).toQ : ℝ) ≤ ((L0924Cq i).toQ : ℝ) := by
  intro i
  have h : (L0924Lo i).toQ ≤ (L0924Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0924Hhi : ∀ i, ((L0924Cq i).toQ : ℝ) ≤ ((L0924Hi i).toQ : ℝ) := by
  intro i
  have h : (L0924Cq i).toQ ≤ (L0924Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0924Hwlo : ∀ i, ((L0924Cq i).toQ : ℝ) - ((L0924Lo i).toQ : ℝ) ≤ ((L0924Wq i).toQ : ℝ) := by
  intro i
  have h : (L0924Cq i).toQ - (L0924Lo i).toQ ≤ (L0924Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0924Hwhi : ∀ i, ((L0924Hi i).toQ : ℝ) - ((L0924Cq i).toQ : ℝ) ≤ ((L0924Wq i).toQ : ℝ) := by
  intro i
  have h : (L0924Hi i).toQ - (L0924Cq i).toQ ≤ (L0924Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0924Ctx : NLCtx L0924Cert :=
  mkCtx L0924Cert L0924Hlo L0924Hhi L0924Hwlo L0924Hwhi

/-- **The packed terminal accepts `L0924`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0924Term : pCheckTerm L0924W L0924Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0924TermPos : ∀ x ∈ L0924Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0924Ctx) L0924W_le L0924W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0924Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0924Shape pshapes_len)
    L0924Shape hpos hfoldPS L0924Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0924Bank {x : Fin 6 → ℝ} (hx : x ∈ L0924Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0924TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0925 -/

def L0925Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0925Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0925Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0925Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0925Cert : NLICert6 := mkRad2Cert L0925Lo L0925Hi L0925Cq L0925Wq

def L0925W : Fin 6 → PInt := rad2W L0925Cert

theorem L0925W_le : ∀ i, (L0925Cert.wq i).toQ ≤ (L0925W i).toQ := rad2W_le _

theorem L0925W_nonneg : ∀ i, 0 ≤ (L0925Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0925Wq i).toQ := by fin_cases i <;> norm_num [L0925Wq, QR.toQ]
  exact h

theorem L0925Shape : L0925Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0925Hlo : ∀ i, ((L0925Lo i).toQ : ℝ) ≤ ((L0925Cq i).toQ : ℝ) := by
  intro i
  have h : (L0925Lo i).toQ ≤ (L0925Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0925Hhi : ∀ i, ((L0925Cq i).toQ : ℝ) ≤ ((L0925Hi i).toQ : ℝ) := by
  intro i
  have h : (L0925Cq i).toQ ≤ (L0925Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0925Hwlo : ∀ i, ((L0925Cq i).toQ : ℝ) - ((L0925Lo i).toQ : ℝ) ≤ ((L0925Wq i).toQ : ℝ) := by
  intro i
  have h : (L0925Cq i).toQ - (L0925Lo i).toQ ≤ (L0925Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0925Hwhi : ∀ i, ((L0925Hi i).toQ : ℝ) - ((L0925Cq i).toQ : ℝ) ≤ ((L0925Wq i).toQ : ℝ) := by
  intro i
  have h : (L0925Hi i).toQ - (L0925Cq i).toQ ≤ (L0925Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0925Ctx : NLCtx L0925Cert :=
  mkCtx L0925Cert L0925Hlo L0925Hhi L0925Hwlo L0925Hwhi

/-- **The packed terminal accepts `L0925`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0925Term : pCheckTerm L0925W L0925Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0925TermPos : ∀ x ∈ L0925Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0925Ctx) L0925W_le L0925W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0925Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0925Shape pshapes_len)
    L0925Shape hpos hfoldPS L0925Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0925Bank {x : Fin 6 → ℝ} (hx : x ∈ L0925Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0925TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0926 -/

def L0926Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0926Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0926Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0926Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0926Cert : NLICert6 := mkRad2Cert L0926Lo L0926Hi L0926Cq L0926Wq

def L0926W : Fin 6 → PInt := rad2W L0926Cert

theorem L0926W_le : ∀ i, (L0926Cert.wq i).toQ ≤ (L0926W i).toQ := rad2W_le _

theorem L0926W_nonneg : ∀ i, 0 ≤ (L0926Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0926Wq i).toQ := by fin_cases i <;> norm_num [L0926Wq, QR.toQ]
  exact h

theorem L0926Shape : L0926Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0926Hlo : ∀ i, ((L0926Lo i).toQ : ℝ) ≤ ((L0926Cq i).toQ : ℝ) := by
  intro i
  have h : (L0926Lo i).toQ ≤ (L0926Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0926Hhi : ∀ i, ((L0926Cq i).toQ : ℝ) ≤ ((L0926Hi i).toQ : ℝ) := by
  intro i
  have h : (L0926Cq i).toQ ≤ (L0926Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0926Hwlo : ∀ i, ((L0926Cq i).toQ : ℝ) - ((L0926Lo i).toQ : ℝ) ≤ ((L0926Wq i).toQ : ℝ) := by
  intro i
  have h : (L0926Cq i).toQ - (L0926Lo i).toQ ≤ (L0926Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0926Hwhi : ∀ i, ((L0926Hi i).toQ : ℝ) - ((L0926Cq i).toQ : ℝ) ≤ ((L0926Wq i).toQ : ℝ) := by
  intro i
  have h : (L0926Hi i).toQ - (L0926Cq i).toQ ≤ (L0926Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0926Ctx : NLCtx L0926Cert :=
  mkCtx L0926Cert L0926Hlo L0926Hhi L0926Hwlo L0926Hwhi

/-- **The packed terminal accepts `L0926`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0926Term : pCheckTerm L0926W L0926Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0926TermPos : ∀ x ∈ L0926Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0926Ctx) L0926W_le L0926W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0926Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0926Shape pshapes_len)
    L0926Shape hpos hfoldPS L0926Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0926Bank {x : Fin 6 → ℝ} (hx : x ∈ L0926Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0926TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0927 -/

def L0927Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0927Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0927Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0927Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0927Cert : NLICert6 := mkRad2Cert L0927Lo L0927Hi L0927Cq L0927Wq

def L0927W : Fin 6 → PInt := rad2W L0927Cert

theorem L0927W_le : ∀ i, (L0927Cert.wq i).toQ ≤ (L0927W i).toQ := rad2W_le _

theorem L0927W_nonneg : ∀ i, 0 ≤ (L0927Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0927Wq i).toQ := by fin_cases i <;> norm_num [L0927Wq, QR.toQ]
  exact h

theorem L0927Shape : L0927Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0927Hlo : ∀ i, ((L0927Lo i).toQ : ℝ) ≤ ((L0927Cq i).toQ : ℝ) := by
  intro i
  have h : (L0927Lo i).toQ ≤ (L0927Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0927Hhi : ∀ i, ((L0927Cq i).toQ : ℝ) ≤ ((L0927Hi i).toQ : ℝ) := by
  intro i
  have h : (L0927Cq i).toQ ≤ (L0927Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0927Hwlo : ∀ i, ((L0927Cq i).toQ : ℝ) - ((L0927Lo i).toQ : ℝ) ≤ ((L0927Wq i).toQ : ℝ) := by
  intro i
  have h : (L0927Cq i).toQ - (L0927Lo i).toQ ≤ (L0927Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0927Hwhi : ∀ i, ((L0927Hi i).toQ : ℝ) - ((L0927Cq i).toQ : ℝ) ≤ ((L0927Wq i).toQ : ℝ) := by
  intro i
  have h : (L0927Hi i).toQ - (L0927Cq i).toQ ≤ (L0927Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0927Ctx : NLCtx L0927Cert :=
  mkCtx L0927Cert L0927Hlo L0927Hhi L0927Hwlo L0927Hwhi

/-- **The packed terminal accepts `L0927`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0927Term : pCheckTerm L0927W L0927Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0927TermPos : ∀ x ∈ L0927Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0927Ctx) L0927W_le L0927W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0927Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0927Shape pshapes_len)
    L0927Shape hpos hfoldPS L0927Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0927Bank {x : Fin 6 → ℝ} (hx : x ∈ L0927Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0927TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
