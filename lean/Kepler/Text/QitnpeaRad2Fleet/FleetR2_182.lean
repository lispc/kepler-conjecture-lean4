/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_182 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2912 -/

def L2912Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2912Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2912Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2912Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2912Cert : NLICert6 := mkRad2Cert L2912Lo L2912Hi L2912Cq L2912Wq

def L2912W : Fin 6 → PInt := rad2W L2912Cert

theorem L2912W_le : ∀ i, (L2912Cert.wq i).toQ ≤ (L2912W i).toQ := rad2W_le _

theorem L2912W_nonneg : ∀ i, 0 ≤ (L2912Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2912Wq i).toQ := by fin_cases i <;> norm_num [L2912Wq, QR.toQ]
  exact h

theorem L2912Shape : L2912Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2912Hlo : ∀ i, ((L2912Lo i).toQ : ℝ) ≤ ((L2912Cq i).toQ : ℝ) := by
  intro i
  have h : (L2912Lo i).toQ ≤ (L2912Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2912Hhi : ∀ i, ((L2912Cq i).toQ : ℝ) ≤ ((L2912Hi i).toQ : ℝ) := by
  intro i
  have h : (L2912Cq i).toQ ≤ (L2912Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2912Hwlo : ∀ i, ((L2912Cq i).toQ : ℝ) - ((L2912Lo i).toQ : ℝ) ≤ ((L2912Wq i).toQ : ℝ) := by
  intro i
  have h : (L2912Cq i).toQ - (L2912Lo i).toQ ≤ (L2912Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2912Hwhi : ∀ i, ((L2912Hi i).toQ : ℝ) - ((L2912Cq i).toQ : ℝ) ≤ ((L2912Wq i).toQ : ℝ) := by
  intro i
  have h : (L2912Hi i).toQ - (L2912Cq i).toQ ≤ (L2912Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2912Ctx : NLCtx L2912Cert :=
  mkCtx L2912Cert L2912Hlo L2912Hhi L2912Hwlo L2912Hwhi

/-- **The packed terminal accepts `L2912`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2912Term : pCheckTerm L2912W L2912Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2912TermPos : ∀ x ∈ L2912Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2912Ctx) L2912W_le L2912W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2912Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2912Shape pshapes_len)
    L2912Shape hpos hfoldPS L2912Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2912Bank {x : Fin 6 → ℝ} (hx : x ∈ L2912Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2912TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2913 -/

def L2913Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2913Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2913Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2913Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2913Cert : NLICert6 := mkRad2Cert L2913Lo L2913Hi L2913Cq L2913Wq

def L2913W : Fin 6 → PInt := rad2W L2913Cert

theorem L2913W_le : ∀ i, (L2913Cert.wq i).toQ ≤ (L2913W i).toQ := rad2W_le _

theorem L2913W_nonneg : ∀ i, 0 ≤ (L2913Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2913Wq i).toQ := by fin_cases i <;> norm_num [L2913Wq, QR.toQ]
  exact h

theorem L2913Shape : L2913Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2913Hlo : ∀ i, ((L2913Lo i).toQ : ℝ) ≤ ((L2913Cq i).toQ : ℝ) := by
  intro i
  have h : (L2913Lo i).toQ ≤ (L2913Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2913Hhi : ∀ i, ((L2913Cq i).toQ : ℝ) ≤ ((L2913Hi i).toQ : ℝ) := by
  intro i
  have h : (L2913Cq i).toQ ≤ (L2913Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2913Hwlo : ∀ i, ((L2913Cq i).toQ : ℝ) - ((L2913Lo i).toQ : ℝ) ≤ ((L2913Wq i).toQ : ℝ) := by
  intro i
  have h : (L2913Cq i).toQ - (L2913Lo i).toQ ≤ (L2913Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2913Hwhi : ∀ i, ((L2913Hi i).toQ : ℝ) - ((L2913Cq i).toQ : ℝ) ≤ ((L2913Wq i).toQ : ℝ) := by
  intro i
  have h : (L2913Hi i).toQ - (L2913Cq i).toQ ≤ (L2913Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2913Ctx : NLCtx L2913Cert :=
  mkCtx L2913Cert L2913Hlo L2913Hhi L2913Hwlo L2913Hwhi

/-- **The packed terminal accepts `L2913`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2913Term : pCheckTerm L2913W L2913Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2913TermPos : ∀ x ∈ L2913Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2913Ctx) L2913W_le L2913W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2913Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2913Shape pshapes_len)
    L2913Shape hpos hfoldPS L2913Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2913Bank {x : Fin 6 → ℝ} (hx : x ∈ L2913Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2913TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2914 -/

def L2914Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2914Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2914Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2914Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2914Cert : NLICert6 := mkRad2Cert L2914Lo L2914Hi L2914Cq L2914Wq

def L2914W : Fin 6 → PInt := rad2W L2914Cert

theorem L2914W_le : ∀ i, (L2914Cert.wq i).toQ ≤ (L2914W i).toQ := rad2W_le _

theorem L2914W_nonneg : ∀ i, 0 ≤ (L2914Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2914Wq i).toQ := by fin_cases i <;> norm_num [L2914Wq, QR.toQ]
  exact h

theorem L2914Shape : L2914Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2914Hlo : ∀ i, ((L2914Lo i).toQ : ℝ) ≤ ((L2914Cq i).toQ : ℝ) := by
  intro i
  have h : (L2914Lo i).toQ ≤ (L2914Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2914Hhi : ∀ i, ((L2914Cq i).toQ : ℝ) ≤ ((L2914Hi i).toQ : ℝ) := by
  intro i
  have h : (L2914Cq i).toQ ≤ (L2914Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2914Hwlo : ∀ i, ((L2914Cq i).toQ : ℝ) - ((L2914Lo i).toQ : ℝ) ≤ ((L2914Wq i).toQ : ℝ) := by
  intro i
  have h : (L2914Cq i).toQ - (L2914Lo i).toQ ≤ (L2914Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2914Hwhi : ∀ i, ((L2914Hi i).toQ : ℝ) - ((L2914Cq i).toQ : ℝ) ≤ ((L2914Wq i).toQ : ℝ) := by
  intro i
  have h : (L2914Hi i).toQ - (L2914Cq i).toQ ≤ (L2914Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2914Ctx : NLCtx L2914Cert :=
  mkCtx L2914Cert L2914Hlo L2914Hhi L2914Hwlo L2914Hwhi

/-- **The packed terminal accepts `L2914`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2914Term : pCheckTerm L2914W L2914Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2914TermPos : ∀ x ∈ L2914Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2914Ctx) L2914W_le L2914W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2914Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2914Shape pshapes_len)
    L2914Shape hpos hfoldPS L2914Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2914Bank {x : Fin 6 → ℝ} (hx : x ∈ L2914Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2914TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2915 -/

def L2915Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2915Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2915Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2915Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2915Cert : NLICert6 := mkRad2Cert L2915Lo L2915Hi L2915Cq L2915Wq

def L2915W : Fin 6 → PInt := rad2W L2915Cert

theorem L2915W_le : ∀ i, (L2915Cert.wq i).toQ ≤ (L2915W i).toQ := rad2W_le _

theorem L2915W_nonneg : ∀ i, 0 ≤ (L2915Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2915Wq i).toQ := by fin_cases i <;> norm_num [L2915Wq, QR.toQ]
  exact h

theorem L2915Shape : L2915Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2915Hlo : ∀ i, ((L2915Lo i).toQ : ℝ) ≤ ((L2915Cq i).toQ : ℝ) := by
  intro i
  have h : (L2915Lo i).toQ ≤ (L2915Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2915Hhi : ∀ i, ((L2915Cq i).toQ : ℝ) ≤ ((L2915Hi i).toQ : ℝ) := by
  intro i
  have h : (L2915Cq i).toQ ≤ (L2915Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2915Hwlo : ∀ i, ((L2915Cq i).toQ : ℝ) - ((L2915Lo i).toQ : ℝ) ≤ ((L2915Wq i).toQ : ℝ) := by
  intro i
  have h : (L2915Cq i).toQ - (L2915Lo i).toQ ≤ (L2915Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2915Hwhi : ∀ i, ((L2915Hi i).toQ : ℝ) - ((L2915Cq i).toQ : ℝ) ≤ ((L2915Wq i).toQ : ℝ) := by
  intro i
  have h : (L2915Hi i).toQ - (L2915Cq i).toQ ≤ (L2915Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2915Ctx : NLCtx L2915Cert :=
  mkCtx L2915Cert L2915Hlo L2915Hhi L2915Hwlo L2915Hwhi

/-- **The packed terminal accepts `L2915`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2915Term : pCheckTerm L2915W L2915Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2915TermPos : ∀ x ∈ L2915Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2915Ctx) L2915W_le L2915W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2915Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2915Shape pshapes_len)
    L2915Shape hpos hfoldPS L2915Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2915Bank {x : Fin 6 → ℝ} (hx : x ∈ L2915Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2915TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2916 -/

def L2916Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2916Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2916Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2916Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2916Cert : NLICert6 := mkRad2Cert L2916Lo L2916Hi L2916Cq L2916Wq

def L2916W : Fin 6 → PInt := rad2W L2916Cert

theorem L2916W_le : ∀ i, (L2916Cert.wq i).toQ ≤ (L2916W i).toQ := rad2W_le _

theorem L2916W_nonneg : ∀ i, 0 ≤ (L2916Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2916Wq i).toQ := by fin_cases i <;> norm_num [L2916Wq, QR.toQ]
  exact h

theorem L2916Shape : L2916Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2916Hlo : ∀ i, ((L2916Lo i).toQ : ℝ) ≤ ((L2916Cq i).toQ : ℝ) := by
  intro i
  have h : (L2916Lo i).toQ ≤ (L2916Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2916Hhi : ∀ i, ((L2916Cq i).toQ : ℝ) ≤ ((L2916Hi i).toQ : ℝ) := by
  intro i
  have h : (L2916Cq i).toQ ≤ (L2916Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2916Hwlo : ∀ i, ((L2916Cq i).toQ : ℝ) - ((L2916Lo i).toQ : ℝ) ≤ ((L2916Wq i).toQ : ℝ) := by
  intro i
  have h : (L2916Cq i).toQ - (L2916Lo i).toQ ≤ (L2916Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2916Hwhi : ∀ i, ((L2916Hi i).toQ : ℝ) - ((L2916Cq i).toQ : ℝ) ≤ ((L2916Wq i).toQ : ℝ) := by
  intro i
  have h : (L2916Hi i).toQ - (L2916Cq i).toQ ≤ (L2916Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2916Ctx : NLCtx L2916Cert :=
  mkCtx L2916Cert L2916Hlo L2916Hhi L2916Hwlo L2916Hwhi

/-- **The packed terminal accepts `L2916`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2916Term : pCheckTerm L2916W L2916Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2916TermPos : ∀ x ∈ L2916Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2916Ctx) L2916W_le L2916W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2916Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2916Shape pshapes_len)
    L2916Shape hpos hfoldPS L2916Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2916Bank {x : Fin 6 → ℝ} (hx : x ∈ L2916Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2916TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2917 -/

def L2917Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2917Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2917Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2917Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2917Cert : NLICert6 := mkRad2Cert L2917Lo L2917Hi L2917Cq L2917Wq

def L2917W : Fin 6 → PInt := rad2W L2917Cert

theorem L2917W_le : ∀ i, (L2917Cert.wq i).toQ ≤ (L2917W i).toQ := rad2W_le _

theorem L2917W_nonneg : ∀ i, 0 ≤ (L2917Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2917Wq i).toQ := by fin_cases i <;> norm_num [L2917Wq, QR.toQ]
  exact h

theorem L2917Shape : L2917Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2917Hlo : ∀ i, ((L2917Lo i).toQ : ℝ) ≤ ((L2917Cq i).toQ : ℝ) := by
  intro i
  have h : (L2917Lo i).toQ ≤ (L2917Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2917Hhi : ∀ i, ((L2917Cq i).toQ : ℝ) ≤ ((L2917Hi i).toQ : ℝ) := by
  intro i
  have h : (L2917Cq i).toQ ≤ (L2917Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2917Hwlo : ∀ i, ((L2917Cq i).toQ : ℝ) - ((L2917Lo i).toQ : ℝ) ≤ ((L2917Wq i).toQ : ℝ) := by
  intro i
  have h : (L2917Cq i).toQ - (L2917Lo i).toQ ≤ (L2917Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2917Hwhi : ∀ i, ((L2917Hi i).toQ : ℝ) - ((L2917Cq i).toQ : ℝ) ≤ ((L2917Wq i).toQ : ℝ) := by
  intro i
  have h : (L2917Hi i).toQ - (L2917Cq i).toQ ≤ (L2917Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2917Ctx : NLCtx L2917Cert :=
  mkCtx L2917Cert L2917Hlo L2917Hhi L2917Hwlo L2917Hwhi

/-- **The packed terminal accepts `L2917`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2917Term : pCheckTerm L2917W L2917Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2917TermPos : ∀ x ∈ L2917Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2917Ctx) L2917W_le L2917W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2917Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2917Shape pshapes_len)
    L2917Shape hpos hfoldPS L2917Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2917Bank {x : Fin 6 → ℝ} (hx : x ∈ L2917Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2917TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2918 -/

def L2918Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2918Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2918Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2918Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2918Cert : NLICert6 := mkRad2Cert L2918Lo L2918Hi L2918Cq L2918Wq

def L2918W : Fin 6 → PInt := rad2W L2918Cert

theorem L2918W_le : ∀ i, (L2918Cert.wq i).toQ ≤ (L2918W i).toQ := rad2W_le _

theorem L2918W_nonneg : ∀ i, 0 ≤ (L2918Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2918Wq i).toQ := by fin_cases i <;> norm_num [L2918Wq, QR.toQ]
  exact h

theorem L2918Shape : L2918Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2918Hlo : ∀ i, ((L2918Lo i).toQ : ℝ) ≤ ((L2918Cq i).toQ : ℝ) := by
  intro i
  have h : (L2918Lo i).toQ ≤ (L2918Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2918Hhi : ∀ i, ((L2918Cq i).toQ : ℝ) ≤ ((L2918Hi i).toQ : ℝ) := by
  intro i
  have h : (L2918Cq i).toQ ≤ (L2918Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2918Hwlo : ∀ i, ((L2918Cq i).toQ : ℝ) - ((L2918Lo i).toQ : ℝ) ≤ ((L2918Wq i).toQ : ℝ) := by
  intro i
  have h : (L2918Cq i).toQ - (L2918Lo i).toQ ≤ (L2918Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2918Hwhi : ∀ i, ((L2918Hi i).toQ : ℝ) - ((L2918Cq i).toQ : ℝ) ≤ ((L2918Wq i).toQ : ℝ) := by
  intro i
  have h : (L2918Hi i).toQ - (L2918Cq i).toQ ≤ (L2918Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2918Ctx : NLCtx L2918Cert :=
  mkCtx L2918Cert L2918Hlo L2918Hhi L2918Hwlo L2918Hwhi

/-- **The packed terminal accepts `L2918`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2918Term : pCheckTerm L2918W L2918Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2918TermPos : ∀ x ∈ L2918Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2918Ctx) L2918W_le L2918W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2918Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2918Shape pshapes_len)
    L2918Shape hpos hfoldPS L2918Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2918Bank {x : Fin 6 → ℝ} (hx : x ∈ L2918Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2918TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2919 -/

def L2919Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2919Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2919Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2919Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2919Cert : NLICert6 := mkRad2Cert L2919Lo L2919Hi L2919Cq L2919Wq

def L2919W : Fin 6 → PInt := rad2W L2919Cert

theorem L2919W_le : ∀ i, (L2919Cert.wq i).toQ ≤ (L2919W i).toQ := rad2W_le _

theorem L2919W_nonneg : ∀ i, 0 ≤ (L2919Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2919Wq i).toQ := by fin_cases i <;> norm_num [L2919Wq, QR.toQ]
  exact h

theorem L2919Shape : L2919Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2919Hlo : ∀ i, ((L2919Lo i).toQ : ℝ) ≤ ((L2919Cq i).toQ : ℝ) := by
  intro i
  have h : (L2919Lo i).toQ ≤ (L2919Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2919Hhi : ∀ i, ((L2919Cq i).toQ : ℝ) ≤ ((L2919Hi i).toQ : ℝ) := by
  intro i
  have h : (L2919Cq i).toQ ≤ (L2919Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2919Hwlo : ∀ i, ((L2919Cq i).toQ : ℝ) - ((L2919Lo i).toQ : ℝ) ≤ ((L2919Wq i).toQ : ℝ) := by
  intro i
  have h : (L2919Cq i).toQ - (L2919Lo i).toQ ≤ (L2919Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2919Hwhi : ∀ i, ((L2919Hi i).toQ : ℝ) - ((L2919Cq i).toQ : ℝ) ≤ ((L2919Wq i).toQ : ℝ) := by
  intro i
  have h : (L2919Hi i).toQ - (L2919Cq i).toQ ≤ (L2919Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2919Ctx : NLCtx L2919Cert :=
  mkCtx L2919Cert L2919Hlo L2919Hhi L2919Hwlo L2919Hwhi

/-- **The packed terminal accepts `L2919`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2919Term : pCheckTerm L2919W L2919Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2919TermPos : ∀ x ∈ L2919Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2919Ctx) L2919W_le L2919W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2919Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2919Shape pshapes_len)
    L2919Shape hpos hfoldPS L2919Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2919Bank {x : Fin 6 → ℝ} (hx : x ∈ L2919Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2919TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2920 -/

def L2920Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2920Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2920Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2920Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2920Cert : NLICert6 := mkRad2Cert L2920Lo L2920Hi L2920Cq L2920Wq

def L2920W : Fin 6 → PInt := rad2W L2920Cert

theorem L2920W_le : ∀ i, (L2920Cert.wq i).toQ ≤ (L2920W i).toQ := rad2W_le _

theorem L2920W_nonneg : ∀ i, 0 ≤ (L2920Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2920Wq i).toQ := by fin_cases i <;> norm_num [L2920Wq, QR.toQ]
  exact h

theorem L2920Shape : L2920Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2920Hlo : ∀ i, ((L2920Lo i).toQ : ℝ) ≤ ((L2920Cq i).toQ : ℝ) := by
  intro i
  have h : (L2920Lo i).toQ ≤ (L2920Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2920Hhi : ∀ i, ((L2920Cq i).toQ : ℝ) ≤ ((L2920Hi i).toQ : ℝ) := by
  intro i
  have h : (L2920Cq i).toQ ≤ (L2920Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2920Hwlo : ∀ i, ((L2920Cq i).toQ : ℝ) - ((L2920Lo i).toQ : ℝ) ≤ ((L2920Wq i).toQ : ℝ) := by
  intro i
  have h : (L2920Cq i).toQ - (L2920Lo i).toQ ≤ (L2920Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2920Hwhi : ∀ i, ((L2920Hi i).toQ : ℝ) - ((L2920Cq i).toQ : ℝ) ≤ ((L2920Wq i).toQ : ℝ) := by
  intro i
  have h : (L2920Hi i).toQ - (L2920Cq i).toQ ≤ (L2920Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2920Ctx : NLCtx L2920Cert :=
  mkCtx L2920Cert L2920Hlo L2920Hhi L2920Hwlo L2920Hwhi

/-- **The packed terminal accepts `L2920`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2920Term : pCheckTerm L2920W L2920Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2920TermPos : ∀ x ∈ L2920Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2920Ctx) L2920W_le L2920W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2920Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2920Shape pshapes_len)
    L2920Shape hpos hfoldPS L2920Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2920Bank {x : Fin 6 → ℝ} (hx : x ∈ L2920Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2920TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2921 -/

def L2921Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2921Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2921Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2921Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2921Cert : NLICert6 := mkRad2Cert L2921Lo L2921Hi L2921Cq L2921Wq

def L2921W : Fin 6 → PInt := rad2W L2921Cert

theorem L2921W_le : ∀ i, (L2921Cert.wq i).toQ ≤ (L2921W i).toQ := rad2W_le _

theorem L2921W_nonneg : ∀ i, 0 ≤ (L2921Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2921Wq i).toQ := by fin_cases i <;> norm_num [L2921Wq, QR.toQ]
  exact h

theorem L2921Shape : L2921Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2921Hlo : ∀ i, ((L2921Lo i).toQ : ℝ) ≤ ((L2921Cq i).toQ : ℝ) := by
  intro i
  have h : (L2921Lo i).toQ ≤ (L2921Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2921Hhi : ∀ i, ((L2921Cq i).toQ : ℝ) ≤ ((L2921Hi i).toQ : ℝ) := by
  intro i
  have h : (L2921Cq i).toQ ≤ (L2921Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2921Hwlo : ∀ i, ((L2921Cq i).toQ : ℝ) - ((L2921Lo i).toQ : ℝ) ≤ ((L2921Wq i).toQ : ℝ) := by
  intro i
  have h : (L2921Cq i).toQ - (L2921Lo i).toQ ≤ (L2921Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2921Hwhi : ∀ i, ((L2921Hi i).toQ : ℝ) - ((L2921Cq i).toQ : ℝ) ≤ ((L2921Wq i).toQ : ℝ) := by
  intro i
  have h : (L2921Hi i).toQ - (L2921Cq i).toQ ≤ (L2921Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2921Ctx : NLCtx L2921Cert :=
  mkCtx L2921Cert L2921Hlo L2921Hhi L2921Hwlo L2921Hwhi

/-- **The packed terminal accepts `L2921`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2921Term : pCheckTerm L2921W L2921Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2921TermPos : ∀ x ∈ L2921Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2921Ctx) L2921W_le L2921W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2921Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2921Shape pshapes_len)
    L2921Shape hpos hfoldPS L2921Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2921Bank {x : Fin 6 → ℝ} (hx : x ∈ L2921Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2921TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2922 -/

def L2922Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2922Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2922Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2922Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2922Cert : NLICert6 := mkRad2Cert L2922Lo L2922Hi L2922Cq L2922Wq

def L2922W : Fin 6 → PInt := rad2W L2922Cert

theorem L2922W_le : ∀ i, (L2922Cert.wq i).toQ ≤ (L2922W i).toQ := rad2W_le _

theorem L2922W_nonneg : ∀ i, 0 ≤ (L2922Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2922Wq i).toQ := by fin_cases i <;> norm_num [L2922Wq, QR.toQ]
  exact h

theorem L2922Shape : L2922Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2922Hlo : ∀ i, ((L2922Lo i).toQ : ℝ) ≤ ((L2922Cq i).toQ : ℝ) := by
  intro i
  have h : (L2922Lo i).toQ ≤ (L2922Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2922Hhi : ∀ i, ((L2922Cq i).toQ : ℝ) ≤ ((L2922Hi i).toQ : ℝ) := by
  intro i
  have h : (L2922Cq i).toQ ≤ (L2922Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2922Hwlo : ∀ i, ((L2922Cq i).toQ : ℝ) - ((L2922Lo i).toQ : ℝ) ≤ ((L2922Wq i).toQ : ℝ) := by
  intro i
  have h : (L2922Cq i).toQ - (L2922Lo i).toQ ≤ (L2922Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2922Hwhi : ∀ i, ((L2922Hi i).toQ : ℝ) - ((L2922Cq i).toQ : ℝ) ≤ ((L2922Wq i).toQ : ℝ) := by
  intro i
  have h : (L2922Hi i).toQ - (L2922Cq i).toQ ≤ (L2922Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2922Ctx : NLCtx L2922Cert :=
  mkCtx L2922Cert L2922Hlo L2922Hhi L2922Hwlo L2922Hwhi

/-- **The packed terminal accepts `L2922`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2922Term : pCheckTerm L2922W L2922Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2922TermPos : ∀ x ∈ L2922Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2922Ctx) L2922W_le L2922W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2922Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2922Shape pshapes_len)
    L2922Shape hpos hfoldPS L2922Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2922Bank {x : Fin 6 → ℝ} (hx : x ∈ L2922Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2922TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2923 -/

def L2923Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2923Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2923Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2923Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2923Cert : NLICert6 := mkRad2Cert L2923Lo L2923Hi L2923Cq L2923Wq

def L2923W : Fin 6 → PInt := rad2W L2923Cert

theorem L2923W_le : ∀ i, (L2923Cert.wq i).toQ ≤ (L2923W i).toQ := rad2W_le _

theorem L2923W_nonneg : ∀ i, 0 ≤ (L2923Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2923Wq i).toQ := by fin_cases i <;> norm_num [L2923Wq, QR.toQ]
  exact h

theorem L2923Shape : L2923Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2923Hlo : ∀ i, ((L2923Lo i).toQ : ℝ) ≤ ((L2923Cq i).toQ : ℝ) := by
  intro i
  have h : (L2923Lo i).toQ ≤ (L2923Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2923Hhi : ∀ i, ((L2923Cq i).toQ : ℝ) ≤ ((L2923Hi i).toQ : ℝ) := by
  intro i
  have h : (L2923Cq i).toQ ≤ (L2923Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2923Hwlo : ∀ i, ((L2923Cq i).toQ : ℝ) - ((L2923Lo i).toQ : ℝ) ≤ ((L2923Wq i).toQ : ℝ) := by
  intro i
  have h : (L2923Cq i).toQ - (L2923Lo i).toQ ≤ (L2923Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2923Hwhi : ∀ i, ((L2923Hi i).toQ : ℝ) - ((L2923Cq i).toQ : ℝ) ≤ ((L2923Wq i).toQ : ℝ) := by
  intro i
  have h : (L2923Hi i).toQ - (L2923Cq i).toQ ≤ (L2923Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2923Ctx : NLCtx L2923Cert :=
  mkCtx L2923Cert L2923Hlo L2923Hhi L2923Hwlo L2923Hwhi

/-- **The packed terminal accepts `L2923`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2923Term : pCheckTerm L2923W L2923Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2923TermPos : ∀ x ∈ L2923Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2923Ctx) L2923W_le L2923W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2923Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2923Shape pshapes_len)
    L2923Shape hpos hfoldPS L2923Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2923Bank {x : Fin 6 → ℝ} (hx : x ∈ L2923Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2923TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2924 -/

def L2924Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2924Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2924Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2924Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2924Cert : NLICert6 := mkRad2Cert L2924Lo L2924Hi L2924Cq L2924Wq

def L2924W : Fin 6 → PInt := rad2W L2924Cert

theorem L2924W_le : ∀ i, (L2924Cert.wq i).toQ ≤ (L2924W i).toQ := rad2W_le _

theorem L2924W_nonneg : ∀ i, 0 ≤ (L2924Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2924Wq i).toQ := by fin_cases i <;> norm_num [L2924Wq, QR.toQ]
  exact h

theorem L2924Shape : L2924Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2924Hlo : ∀ i, ((L2924Lo i).toQ : ℝ) ≤ ((L2924Cq i).toQ : ℝ) := by
  intro i
  have h : (L2924Lo i).toQ ≤ (L2924Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2924Hhi : ∀ i, ((L2924Cq i).toQ : ℝ) ≤ ((L2924Hi i).toQ : ℝ) := by
  intro i
  have h : (L2924Cq i).toQ ≤ (L2924Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2924Hwlo : ∀ i, ((L2924Cq i).toQ : ℝ) - ((L2924Lo i).toQ : ℝ) ≤ ((L2924Wq i).toQ : ℝ) := by
  intro i
  have h : (L2924Cq i).toQ - (L2924Lo i).toQ ≤ (L2924Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2924Hwhi : ∀ i, ((L2924Hi i).toQ : ℝ) - ((L2924Cq i).toQ : ℝ) ≤ ((L2924Wq i).toQ : ℝ) := by
  intro i
  have h : (L2924Hi i).toQ - (L2924Cq i).toQ ≤ (L2924Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2924Ctx : NLCtx L2924Cert :=
  mkCtx L2924Cert L2924Hlo L2924Hhi L2924Hwlo L2924Hwhi

/-- **The packed terminal accepts `L2924`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2924Term : pCheckTerm L2924W L2924Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2924TermPos : ∀ x ∈ L2924Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2924Ctx) L2924W_le L2924W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2924Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2924Shape pshapes_len)
    L2924Shape hpos hfoldPS L2924Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2924Bank {x : Fin 6 → ℝ} (hx : x ∈ L2924Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2924TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2925 -/

def L2925Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2925Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2925Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2925Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2925Cert : NLICert6 := mkRad2Cert L2925Lo L2925Hi L2925Cq L2925Wq

def L2925W : Fin 6 → PInt := rad2W L2925Cert

theorem L2925W_le : ∀ i, (L2925Cert.wq i).toQ ≤ (L2925W i).toQ := rad2W_le _

theorem L2925W_nonneg : ∀ i, 0 ≤ (L2925Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2925Wq i).toQ := by fin_cases i <;> norm_num [L2925Wq, QR.toQ]
  exact h

theorem L2925Shape : L2925Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2925Hlo : ∀ i, ((L2925Lo i).toQ : ℝ) ≤ ((L2925Cq i).toQ : ℝ) := by
  intro i
  have h : (L2925Lo i).toQ ≤ (L2925Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2925Hhi : ∀ i, ((L2925Cq i).toQ : ℝ) ≤ ((L2925Hi i).toQ : ℝ) := by
  intro i
  have h : (L2925Cq i).toQ ≤ (L2925Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2925Hwlo : ∀ i, ((L2925Cq i).toQ : ℝ) - ((L2925Lo i).toQ : ℝ) ≤ ((L2925Wq i).toQ : ℝ) := by
  intro i
  have h : (L2925Cq i).toQ - (L2925Lo i).toQ ≤ (L2925Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2925Hwhi : ∀ i, ((L2925Hi i).toQ : ℝ) - ((L2925Cq i).toQ : ℝ) ≤ ((L2925Wq i).toQ : ℝ) := by
  intro i
  have h : (L2925Hi i).toQ - (L2925Cq i).toQ ≤ (L2925Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2925Ctx : NLCtx L2925Cert :=
  mkCtx L2925Cert L2925Hlo L2925Hhi L2925Hwlo L2925Hwhi

/-- **The packed terminal accepts `L2925`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2925Term : pCheckTerm L2925W L2925Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2925TermPos : ∀ x ∈ L2925Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2925Ctx) L2925W_le L2925W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2925Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2925Shape pshapes_len)
    L2925Shape hpos hfoldPS L2925Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2925Bank {x : Fin 6 → ℝ} (hx : x ∈ L2925Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2925TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2926 -/

def L2926Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2926Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2926Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2926Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2926Cert : NLICert6 := mkRad2Cert L2926Lo L2926Hi L2926Cq L2926Wq

def L2926W : Fin 6 → PInt := rad2W L2926Cert

theorem L2926W_le : ∀ i, (L2926Cert.wq i).toQ ≤ (L2926W i).toQ := rad2W_le _

theorem L2926W_nonneg : ∀ i, 0 ≤ (L2926Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2926Wq i).toQ := by fin_cases i <;> norm_num [L2926Wq, QR.toQ]
  exact h

theorem L2926Shape : L2926Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2926Hlo : ∀ i, ((L2926Lo i).toQ : ℝ) ≤ ((L2926Cq i).toQ : ℝ) := by
  intro i
  have h : (L2926Lo i).toQ ≤ (L2926Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2926Hhi : ∀ i, ((L2926Cq i).toQ : ℝ) ≤ ((L2926Hi i).toQ : ℝ) := by
  intro i
  have h : (L2926Cq i).toQ ≤ (L2926Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2926Hwlo : ∀ i, ((L2926Cq i).toQ : ℝ) - ((L2926Lo i).toQ : ℝ) ≤ ((L2926Wq i).toQ : ℝ) := by
  intro i
  have h : (L2926Cq i).toQ - (L2926Lo i).toQ ≤ (L2926Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2926Hwhi : ∀ i, ((L2926Hi i).toQ : ℝ) - ((L2926Cq i).toQ : ℝ) ≤ ((L2926Wq i).toQ : ℝ) := by
  intro i
  have h : (L2926Hi i).toQ - (L2926Cq i).toQ ≤ (L2926Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2926Ctx : NLCtx L2926Cert :=
  mkCtx L2926Cert L2926Hlo L2926Hhi L2926Hwlo L2926Hwhi

/-- **The packed terminal accepts `L2926`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2926Term : pCheckTerm L2926W L2926Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2926TermPos : ∀ x ∈ L2926Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2926Ctx) L2926W_le L2926W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2926Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2926Shape pshapes_len)
    L2926Shape hpos hfoldPS L2926Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2926Bank {x : Fin 6 → ℝ} (hx : x ∈ L2926Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2926TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2927 -/

def L2927Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2927Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2927Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2927Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2927Cert : NLICert6 := mkRad2Cert L2927Lo L2927Hi L2927Cq L2927Wq

def L2927W : Fin 6 → PInt := rad2W L2927Cert

theorem L2927W_le : ∀ i, (L2927Cert.wq i).toQ ≤ (L2927W i).toQ := rad2W_le _

theorem L2927W_nonneg : ∀ i, 0 ≤ (L2927Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2927Wq i).toQ := by fin_cases i <;> norm_num [L2927Wq, QR.toQ]
  exact h

theorem L2927Shape : L2927Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2927Hlo : ∀ i, ((L2927Lo i).toQ : ℝ) ≤ ((L2927Cq i).toQ : ℝ) := by
  intro i
  have h : (L2927Lo i).toQ ≤ (L2927Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2927Hhi : ∀ i, ((L2927Cq i).toQ : ℝ) ≤ ((L2927Hi i).toQ : ℝ) := by
  intro i
  have h : (L2927Cq i).toQ ≤ (L2927Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2927Hwlo : ∀ i, ((L2927Cq i).toQ : ℝ) - ((L2927Lo i).toQ : ℝ) ≤ ((L2927Wq i).toQ : ℝ) := by
  intro i
  have h : (L2927Cq i).toQ - (L2927Lo i).toQ ≤ (L2927Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2927Hwhi : ∀ i, ((L2927Hi i).toQ : ℝ) - ((L2927Cq i).toQ : ℝ) ≤ ((L2927Wq i).toQ : ℝ) := by
  intro i
  have h : (L2927Hi i).toQ - (L2927Cq i).toQ ≤ (L2927Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2927Ctx : NLCtx L2927Cert :=
  mkCtx L2927Cert L2927Hlo L2927Hhi L2927Hwlo L2927Hwhi

/-- **The packed terminal accepts `L2927`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2927Term : pCheckTerm L2927W L2927Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2927TermPos : ∀ x ∈ L2927Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2927Ctx) L2927W_le L2927W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2927Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2927Shape pshapes_len)
    L2927Shape hpos hfoldPS L2927Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2927Bank {x : Fin 6 → ℝ} (hx : x ∈ L2927Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2927TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
