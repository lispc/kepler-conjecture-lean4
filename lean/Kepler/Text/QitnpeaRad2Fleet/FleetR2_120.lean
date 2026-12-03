/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_120 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1920 -/

def L1920Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1920Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1920Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1920Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1920Cert : NLICert6 := mkRad2Cert L1920Lo L1920Hi L1920Cq L1920Wq

def L1920W : Fin 6 → PInt := rad2W L1920Cert

theorem L1920W_le : ∀ i, (L1920Cert.wq i).toQ ≤ (L1920W i).toQ := rad2W_le _

theorem L1920W_nonneg : ∀ i, 0 ≤ (L1920Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1920Wq i).toQ := by fin_cases i <;> norm_num [L1920Wq, QR.toQ]
  exact h

theorem L1920Shape : L1920Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1920Hlo : ∀ i, ((L1920Lo i).toQ : ℝ) ≤ ((L1920Cq i).toQ : ℝ) := by
  intro i
  have h : (L1920Lo i).toQ ≤ (L1920Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1920Hhi : ∀ i, ((L1920Cq i).toQ : ℝ) ≤ ((L1920Hi i).toQ : ℝ) := by
  intro i
  have h : (L1920Cq i).toQ ≤ (L1920Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1920Hwlo : ∀ i, ((L1920Cq i).toQ : ℝ) - ((L1920Lo i).toQ : ℝ) ≤ ((L1920Wq i).toQ : ℝ) := by
  intro i
  have h : (L1920Cq i).toQ - (L1920Lo i).toQ ≤ (L1920Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1920Hwhi : ∀ i, ((L1920Hi i).toQ : ℝ) - ((L1920Cq i).toQ : ℝ) ≤ ((L1920Wq i).toQ : ℝ) := by
  intro i
  have h : (L1920Hi i).toQ - (L1920Cq i).toQ ≤ (L1920Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1920Ctx : NLCtx L1920Cert :=
  mkCtx L1920Cert L1920Hlo L1920Hhi L1920Hwlo L1920Hwhi

/-- **The packed terminal accepts `L1920`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1920Term : pCheckTerm L1920W L1920Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1920TermPos : ∀ x ∈ L1920Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1920Ctx) L1920W_le L1920W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1920Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1920Shape pshapes_len)
    L1920Shape hpos hfoldPS L1920Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1920Bank {x : Fin 6 → ℝ} (hx : x ∈ L1920Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1920TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1921 -/

def L1921Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1921Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1921Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1921Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1921Cert : NLICert6 := mkRad2Cert L1921Lo L1921Hi L1921Cq L1921Wq

def L1921W : Fin 6 → PInt := rad2W L1921Cert

theorem L1921W_le : ∀ i, (L1921Cert.wq i).toQ ≤ (L1921W i).toQ := rad2W_le _

theorem L1921W_nonneg : ∀ i, 0 ≤ (L1921Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1921Wq i).toQ := by fin_cases i <;> norm_num [L1921Wq, QR.toQ]
  exact h

theorem L1921Shape : L1921Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1921Hlo : ∀ i, ((L1921Lo i).toQ : ℝ) ≤ ((L1921Cq i).toQ : ℝ) := by
  intro i
  have h : (L1921Lo i).toQ ≤ (L1921Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1921Hhi : ∀ i, ((L1921Cq i).toQ : ℝ) ≤ ((L1921Hi i).toQ : ℝ) := by
  intro i
  have h : (L1921Cq i).toQ ≤ (L1921Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1921Hwlo : ∀ i, ((L1921Cq i).toQ : ℝ) - ((L1921Lo i).toQ : ℝ) ≤ ((L1921Wq i).toQ : ℝ) := by
  intro i
  have h : (L1921Cq i).toQ - (L1921Lo i).toQ ≤ (L1921Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1921Hwhi : ∀ i, ((L1921Hi i).toQ : ℝ) - ((L1921Cq i).toQ : ℝ) ≤ ((L1921Wq i).toQ : ℝ) := by
  intro i
  have h : (L1921Hi i).toQ - (L1921Cq i).toQ ≤ (L1921Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1921Ctx : NLCtx L1921Cert :=
  mkCtx L1921Cert L1921Hlo L1921Hhi L1921Hwlo L1921Hwhi

/-- **The packed terminal accepts `L1921`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1921Term : pCheckTerm L1921W L1921Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1921TermPos : ∀ x ∈ L1921Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1921Ctx) L1921W_le L1921W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1921Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1921Shape pshapes_len)
    L1921Shape hpos hfoldPS L1921Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1921Bank {x : Fin 6 → ℝ} (hx : x ∈ L1921Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1921TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1922 -/

def L1922Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1922Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1922Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1922Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1922Cert : NLICert6 := mkRad2Cert L1922Lo L1922Hi L1922Cq L1922Wq

def L1922W : Fin 6 → PInt := rad2W L1922Cert

theorem L1922W_le : ∀ i, (L1922Cert.wq i).toQ ≤ (L1922W i).toQ := rad2W_le _

theorem L1922W_nonneg : ∀ i, 0 ≤ (L1922Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1922Wq i).toQ := by fin_cases i <;> norm_num [L1922Wq, QR.toQ]
  exact h

theorem L1922Shape : L1922Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1922Hlo : ∀ i, ((L1922Lo i).toQ : ℝ) ≤ ((L1922Cq i).toQ : ℝ) := by
  intro i
  have h : (L1922Lo i).toQ ≤ (L1922Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1922Hhi : ∀ i, ((L1922Cq i).toQ : ℝ) ≤ ((L1922Hi i).toQ : ℝ) := by
  intro i
  have h : (L1922Cq i).toQ ≤ (L1922Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1922Hwlo : ∀ i, ((L1922Cq i).toQ : ℝ) - ((L1922Lo i).toQ : ℝ) ≤ ((L1922Wq i).toQ : ℝ) := by
  intro i
  have h : (L1922Cq i).toQ - (L1922Lo i).toQ ≤ (L1922Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1922Hwhi : ∀ i, ((L1922Hi i).toQ : ℝ) - ((L1922Cq i).toQ : ℝ) ≤ ((L1922Wq i).toQ : ℝ) := by
  intro i
  have h : (L1922Hi i).toQ - (L1922Cq i).toQ ≤ (L1922Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1922Ctx : NLCtx L1922Cert :=
  mkCtx L1922Cert L1922Hlo L1922Hhi L1922Hwlo L1922Hwhi

/-- **The packed terminal accepts `L1922`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1922Term : pCheckTerm L1922W L1922Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1922TermPos : ∀ x ∈ L1922Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1922Ctx) L1922W_le L1922W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1922Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1922Shape pshapes_len)
    L1922Shape hpos hfoldPS L1922Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1922Bank {x : Fin 6 → ℝ} (hx : x ∈ L1922Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1922TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1923 -/

def L1923Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1923Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1923Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1923Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1923Cert : NLICert6 := mkRad2Cert L1923Lo L1923Hi L1923Cq L1923Wq

def L1923W : Fin 6 → PInt := rad2W L1923Cert

theorem L1923W_le : ∀ i, (L1923Cert.wq i).toQ ≤ (L1923W i).toQ := rad2W_le _

theorem L1923W_nonneg : ∀ i, 0 ≤ (L1923Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1923Wq i).toQ := by fin_cases i <;> norm_num [L1923Wq, QR.toQ]
  exact h

theorem L1923Shape : L1923Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1923Hlo : ∀ i, ((L1923Lo i).toQ : ℝ) ≤ ((L1923Cq i).toQ : ℝ) := by
  intro i
  have h : (L1923Lo i).toQ ≤ (L1923Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1923Hhi : ∀ i, ((L1923Cq i).toQ : ℝ) ≤ ((L1923Hi i).toQ : ℝ) := by
  intro i
  have h : (L1923Cq i).toQ ≤ (L1923Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1923Hwlo : ∀ i, ((L1923Cq i).toQ : ℝ) - ((L1923Lo i).toQ : ℝ) ≤ ((L1923Wq i).toQ : ℝ) := by
  intro i
  have h : (L1923Cq i).toQ - (L1923Lo i).toQ ≤ (L1923Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1923Hwhi : ∀ i, ((L1923Hi i).toQ : ℝ) - ((L1923Cq i).toQ : ℝ) ≤ ((L1923Wq i).toQ : ℝ) := by
  intro i
  have h : (L1923Hi i).toQ - (L1923Cq i).toQ ≤ (L1923Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1923Ctx : NLCtx L1923Cert :=
  mkCtx L1923Cert L1923Hlo L1923Hhi L1923Hwlo L1923Hwhi

/-- **The packed terminal accepts `L1923`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1923Term : pCheckTerm L1923W L1923Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1923TermPos : ∀ x ∈ L1923Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1923Ctx) L1923W_le L1923W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1923Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1923Shape pshapes_len)
    L1923Shape hpos hfoldPS L1923Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1923Bank {x : Fin 6 → ℝ} (hx : x ∈ L1923Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1923TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1924 -/

def L1924Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1924Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1924Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1924Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1924Cert : NLICert6 := mkRad2Cert L1924Lo L1924Hi L1924Cq L1924Wq

def L1924W : Fin 6 → PInt := rad2W L1924Cert

theorem L1924W_le : ∀ i, (L1924Cert.wq i).toQ ≤ (L1924W i).toQ := rad2W_le _

theorem L1924W_nonneg : ∀ i, 0 ≤ (L1924Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1924Wq i).toQ := by fin_cases i <;> norm_num [L1924Wq, QR.toQ]
  exact h

theorem L1924Shape : L1924Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1924Hlo : ∀ i, ((L1924Lo i).toQ : ℝ) ≤ ((L1924Cq i).toQ : ℝ) := by
  intro i
  have h : (L1924Lo i).toQ ≤ (L1924Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1924Hhi : ∀ i, ((L1924Cq i).toQ : ℝ) ≤ ((L1924Hi i).toQ : ℝ) := by
  intro i
  have h : (L1924Cq i).toQ ≤ (L1924Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1924Hwlo : ∀ i, ((L1924Cq i).toQ : ℝ) - ((L1924Lo i).toQ : ℝ) ≤ ((L1924Wq i).toQ : ℝ) := by
  intro i
  have h : (L1924Cq i).toQ - (L1924Lo i).toQ ≤ (L1924Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1924Hwhi : ∀ i, ((L1924Hi i).toQ : ℝ) - ((L1924Cq i).toQ : ℝ) ≤ ((L1924Wq i).toQ : ℝ) := by
  intro i
  have h : (L1924Hi i).toQ - (L1924Cq i).toQ ≤ (L1924Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1924Ctx : NLCtx L1924Cert :=
  mkCtx L1924Cert L1924Hlo L1924Hhi L1924Hwlo L1924Hwhi

/-- **The packed terminal accepts `L1924`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1924Term : pCheckTerm L1924W L1924Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1924TermPos : ∀ x ∈ L1924Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1924Ctx) L1924W_le L1924W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1924Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1924Shape pshapes_len)
    L1924Shape hpos hfoldPS L1924Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1924Bank {x : Fin 6 → ℝ} (hx : x ∈ L1924Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1924TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1925 -/

def L1925Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1925Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1925Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1925Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1925Cert : NLICert6 := mkRad2Cert L1925Lo L1925Hi L1925Cq L1925Wq

def L1925W : Fin 6 → PInt := rad2W L1925Cert

theorem L1925W_le : ∀ i, (L1925Cert.wq i).toQ ≤ (L1925W i).toQ := rad2W_le _

theorem L1925W_nonneg : ∀ i, 0 ≤ (L1925Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1925Wq i).toQ := by fin_cases i <;> norm_num [L1925Wq, QR.toQ]
  exact h

theorem L1925Shape : L1925Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1925Hlo : ∀ i, ((L1925Lo i).toQ : ℝ) ≤ ((L1925Cq i).toQ : ℝ) := by
  intro i
  have h : (L1925Lo i).toQ ≤ (L1925Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1925Hhi : ∀ i, ((L1925Cq i).toQ : ℝ) ≤ ((L1925Hi i).toQ : ℝ) := by
  intro i
  have h : (L1925Cq i).toQ ≤ (L1925Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1925Hwlo : ∀ i, ((L1925Cq i).toQ : ℝ) - ((L1925Lo i).toQ : ℝ) ≤ ((L1925Wq i).toQ : ℝ) := by
  intro i
  have h : (L1925Cq i).toQ - (L1925Lo i).toQ ≤ (L1925Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1925Hwhi : ∀ i, ((L1925Hi i).toQ : ℝ) - ((L1925Cq i).toQ : ℝ) ≤ ((L1925Wq i).toQ : ℝ) := by
  intro i
  have h : (L1925Hi i).toQ - (L1925Cq i).toQ ≤ (L1925Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1925Ctx : NLCtx L1925Cert :=
  mkCtx L1925Cert L1925Hlo L1925Hhi L1925Hwlo L1925Hwhi

/-- **The packed terminal accepts `L1925`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1925Term : pCheckTerm L1925W L1925Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1925TermPos : ∀ x ∈ L1925Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1925Ctx) L1925W_le L1925W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1925Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1925Shape pshapes_len)
    L1925Shape hpos hfoldPS L1925Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1925Bank {x : Fin 6 → ℝ} (hx : x ∈ L1925Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1925TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1926 -/

def L1926Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1926Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1926Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1926Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1926Cert : NLICert6 := mkRad2Cert L1926Lo L1926Hi L1926Cq L1926Wq

def L1926W : Fin 6 → PInt := rad2W L1926Cert

theorem L1926W_le : ∀ i, (L1926Cert.wq i).toQ ≤ (L1926W i).toQ := rad2W_le _

theorem L1926W_nonneg : ∀ i, 0 ≤ (L1926Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1926Wq i).toQ := by fin_cases i <;> norm_num [L1926Wq, QR.toQ]
  exact h

theorem L1926Shape : L1926Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1926Hlo : ∀ i, ((L1926Lo i).toQ : ℝ) ≤ ((L1926Cq i).toQ : ℝ) := by
  intro i
  have h : (L1926Lo i).toQ ≤ (L1926Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1926Hhi : ∀ i, ((L1926Cq i).toQ : ℝ) ≤ ((L1926Hi i).toQ : ℝ) := by
  intro i
  have h : (L1926Cq i).toQ ≤ (L1926Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1926Hwlo : ∀ i, ((L1926Cq i).toQ : ℝ) - ((L1926Lo i).toQ : ℝ) ≤ ((L1926Wq i).toQ : ℝ) := by
  intro i
  have h : (L1926Cq i).toQ - (L1926Lo i).toQ ≤ (L1926Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1926Hwhi : ∀ i, ((L1926Hi i).toQ : ℝ) - ((L1926Cq i).toQ : ℝ) ≤ ((L1926Wq i).toQ : ℝ) := by
  intro i
  have h : (L1926Hi i).toQ - (L1926Cq i).toQ ≤ (L1926Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1926Ctx : NLCtx L1926Cert :=
  mkCtx L1926Cert L1926Hlo L1926Hhi L1926Hwlo L1926Hwhi

/-- **The packed terminal accepts `L1926`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1926Term : pCheckTerm L1926W L1926Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1926TermPos : ∀ x ∈ L1926Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1926Ctx) L1926W_le L1926W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1926Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1926Shape pshapes_len)
    L1926Shape hpos hfoldPS L1926Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1926Bank {x : Fin 6 → ℝ} (hx : x ∈ L1926Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1926TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1927 -/

def L1927Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1927Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1927Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1927Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1927Cert : NLICert6 := mkRad2Cert L1927Lo L1927Hi L1927Cq L1927Wq

def L1927W : Fin 6 → PInt := rad2W L1927Cert

theorem L1927W_le : ∀ i, (L1927Cert.wq i).toQ ≤ (L1927W i).toQ := rad2W_le _

theorem L1927W_nonneg : ∀ i, 0 ≤ (L1927Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1927Wq i).toQ := by fin_cases i <;> norm_num [L1927Wq, QR.toQ]
  exact h

theorem L1927Shape : L1927Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1927Hlo : ∀ i, ((L1927Lo i).toQ : ℝ) ≤ ((L1927Cq i).toQ : ℝ) := by
  intro i
  have h : (L1927Lo i).toQ ≤ (L1927Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1927Hhi : ∀ i, ((L1927Cq i).toQ : ℝ) ≤ ((L1927Hi i).toQ : ℝ) := by
  intro i
  have h : (L1927Cq i).toQ ≤ (L1927Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1927Hwlo : ∀ i, ((L1927Cq i).toQ : ℝ) - ((L1927Lo i).toQ : ℝ) ≤ ((L1927Wq i).toQ : ℝ) := by
  intro i
  have h : (L1927Cq i).toQ - (L1927Lo i).toQ ≤ (L1927Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1927Hwhi : ∀ i, ((L1927Hi i).toQ : ℝ) - ((L1927Cq i).toQ : ℝ) ≤ ((L1927Wq i).toQ : ℝ) := by
  intro i
  have h : (L1927Hi i).toQ - (L1927Cq i).toQ ≤ (L1927Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1927Ctx : NLCtx L1927Cert :=
  mkCtx L1927Cert L1927Hlo L1927Hhi L1927Hwlo L1927Hwhi

/-- **The packed terminal accepts `L1927`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1927Term : pCheckTerm L1927W L1927Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1927TermPos : ∀ x ∈ L1927Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1927Ctx) L1927W_le L1927W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1927Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1927Shape pshapes_len)
    L1927Shape hpos hfoldPS L1927Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1927Bank {x : Fin 6 → ℝ} (hx : x ∈ L1927Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1927TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1928 -/

def L1928Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1928Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1928Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1928Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1928Cert : NLICert6 := mkRad2Cert L1928Lo L1928Hi L1928Cq L1928Wq

def L1928W : Fin 6 → PInt := rad2W L1928Cert

theorem L1928W_le : ∀ i, (L1928Cert.wq i).toQ ≤ (L1928W i).toQ := rad2W_le _

theorem L1928W_nonneg : ∀ i, 0 ≤ (L1928Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1928Wq i).toQ := by fin_cases i <;> norm_num [L1928Wq, QR.toQ]
  exact h

theorem L1928Shape : L1928Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1928Hlo : ∀ i, ((L1928Lo i).toQ : ℝ) ≤ ((L1928Cq i).toQ : ℝ) := by
  intro i
  have h : (L1928Lo i).toQ ≤ (L1928Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1928Hhi : ∀ i, ((L1928Cq i).toQ : ℝ) ≤ ((L1928Hi i).toQ : ℝ) := by
  intro i
  have h : (L1928Cq i).toQ ≤ (L1928Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1928Hwlo : ∀ i, ((L1928Cq i).toQ : ℝ) - ((L1928Lo i).toQ : ℝ) ≤ ((L1928Wq i).toQ : ℝ) := by
  intro i
  have h : (L1928Cq i).toQ - (L1928Lo i).toQ ≤ (L1928Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1928Hwhi : ∀ i, ((L1928Hi i).toQ : ℝ) - ((L1928Cq i).toQ : ℝ) ≤ ((L1928Wq i).toQ : ℝ) := by
  intro i
  have h : (L1928Hi i).toQ - (L1928Cq i).toQ ≤ (L1928Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1928Ctx : NLCtx L1928Cert :=
  mkCtx L1928Cert L1928Hlo L1928Hhi L1928Hwlo L1928Hwhi

/-- **The packed terminal accepts `L1928`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1928Term : pCheckTerm L1928W L1928Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1928TermPos : ∀ x ∈ L1928Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1928Ctx) L1928W_le L1928W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1928Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1928Shape pshapes_len)
    L1928Shape hpos hfoldPS L1928Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1928Bank {x : Fin 6 → ℝ} (hx : x ∈ L1928Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1928TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1929 -/

def L1929Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1929Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1929Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1929Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1929Cert : NLICert6 := mkRad2Cert L1929Lo L1929Hi L1929Cq L1929Wq

def L1929W : Fin 6 → PInt := rad2W L1929Cert

theorem L1929W_le : ∀ i, (L1929Cert.wq i).toQ ≤ (L1929W i).toQ := rad2W_le _

theorem L1929W_nonneg : ∀ i, 0 ≤ (L1929Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1929Wq i).toQ := by fin_cases i <;> norm_num [L1929Wq, QR.toQ]
  exact h

theorem L1929Shape : L1929Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1929Hlo : ∀ i, ((L1929Lo i).toQ : ℝ) ≤ ((L1929Cq i).toQ : ℝ) := by
  intro i
  have h : (L1929Lo i).toQ ≤ (L1929Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1929Hhi : ∀ i, ((L1929Cq i).toQ : ℝ) ≤ ((L1929Hi i).toQ : ℝ) := by
  intro i
  have h : (L1929Cq i).toQ ≤ (L1929Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1929Hwlo : ∀ i, ((L1929Cq i).toQ : ℝ) - ((L1929Lo i).toQ : ℝ) ≤ ((L1929Wq i).toQ : ℝ) := by
  intro i
  have h : (L1929Cq i).toQ - (L1929Lo i).toQ ≤ (L1929Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1929Hwhi : ∀ i, ((L1929Hi i).toQ : ℝ) - ((L1929Cq i).toQ : ℝ) ≤ ((L1929Wq i).toQ : ℝ) := by
  intro i
  have h : (L1929Hi i).toQ - (L1929Cq i).toQ ≤ (L1929Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1929Ctx : NLCtx L1929Cert :=
  mkCtx L1929Cert L1929Hlo L1929Hhi L1929Hwlo L1929Hwhi

/-- **The packed terminal accepts `L1929`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1929Term : pCheckTerm L1929W L1929Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1929TermPos : ∀ x ∈ L1929Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1929Ctx) L1929W_le L1929W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1929Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1929Shape pshapes_len)
    L1929Shape hpos hfoldPS L1929Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1929Bank {x : Fin 6 → ℝ} (hx : x ∈ L1929Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1929TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1930 -/

def L1930Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1930Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1930Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1930Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1930Cert : NLICert6 := mkRad2Cert L1930Lo L1930Hi L1930Cq L1930Wq

def L1930W : Fin 6 → PInt := rad2W L1930Cert

theorem L1930W_le : ∀ i, (L1930Cert.wq i).toQ ≤ (L1930W i).toQ := rad2W_le _

theorem L1930W_nonneg : ∀ i, 0 ≤ (L1930Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1930Wq i).toQ := by fin_cases i <;> norm_num [L1930Wq, QR.toQ]
  exact h

theorem L1930Shape : L1930Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1930Hlo : ∀ i, ((L1930Lo i).toQ : ℝ) ≤ ((L1930Cq i).toQ : ℝ) := by
  intro i
  have h : (L1930Lo i).toQ ≤ (L1930Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1930Hhi : ∀ i, ((L1930Cq i).toQ : ℝ) ≤ ((L1930Hi i).toQ : ℝ) := by
  intro i
  have h : (L1930Cq i).toQ ≤ (L1930Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1930Hwlo : ∀ i, ((L1930Cq i).toQ : ℝ) - ((L1930Lo i).toQ : ℝ) ≤ ((L1930Wq i).toQ : ℝ) := by
  intro i
  have h : (L1930Cq i).toQ - (L1930Lo i).toQ ≤ (L1930Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1930Hwhi : ∀ i, ((L1930Hi i).toQ : ℝ) - ((L1930Cq i).toQ : ℝ) ≤ ((L1930Wq i).toQ : ℝ) := by
  intro i
  have h : (L1930Hi i).toQ - (L1930Cq i).toQ ≤ (L1930Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1930Ctx : NLCtx L1930Cert :=
  mkCtx L1930Cert L1930Hlo L1930Hhi L1930Hwlo L1930Hwhi

/-- **The packed terminal accepts `L1930`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1930Term : pCheckTerm L1930W L1930Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1930TermPos : ∀ x ∈ L1930Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1930Ctx) L1930W_le L1930W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1930Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1930Shape pshapes_len)
    L1930Shape hpos hfoldPS L1930Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1930Bank {x : Fin 6 → ℝ} (hx : x ∈ L1930Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1930TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1931 -/

def L1931Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1931Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1931Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1931Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1931Cert : NLICert6 := mkRad2Cert L1931Lo L1931Hi L1931Cq L1931Wq

def L1931W : Fin 6 → PInt := rad2W L1931Cert

theorem L1931W_le : ∀ i, (L1931Cert.wq i).toQ ≤ (L1931W i).toQ := rad2W_le _

theorem L1931W_nonneg : ∀ i, 0 ≤ (L1931Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1931Wq i).toQ := by fin_cases i <;> norm_num [L1931Wq, QR.toQ]
  exact h

theorem L1931Shape : L1931Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1931Hlo : ∀ i, ((L1931Lo i).toQ : ℝ) ≤ ((L1931Cq i).toQ : ℝ) := by
  intro i
  have h : (L1931Lo i).toQ ≤ (L1931Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1931Hhi : ∀ i, ((L1931Cq i).toQ : ℝ) ≤ ((L1931Hi i).toQ : ℝ) := by
  intro i
  have h : (L1931Cq i).toQ ≤ (L1931Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1931Hwlo : ∀ i, ((L1931Cq i).toQ : ℝ) - ((L1931Lo i).toQ : ℝ) ≤ ((L1931Wq i).toQ : ℝ) := by
  intro i
  have h : (L1931Cq i).toQ - (L1931Lo i).toQ ≤ (L1931Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1931Hwhi : ∀ i, ((L1931Hi i).toQ : ℝ) - ((L1931Cq i).toQ : ℝ) ≤ ((L1931Wq i).toQ : ℝ) := by
  intro i
  have h : (L1931Hi i).toQ - (L1931Cq i).toQ ≤ (L1931Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1931Ctx : NLCtx L1931Cert :=
  mkCtx L1931Cert L1931Hlo L1931Hhi L1931Hwlo L1931Hwhi

/-- **The packed terminal accepts `L1931`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1931Term : pCheckTerm L1931W L1931Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1931TermPos : ∀ x ∈ L1931Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1931Ctx) L1931W_le L1931W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1931Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1931Shape pshapes_len)
    L1931Shape hpos hfoldPS L1931Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1931Bank {x : Fin 6 → ℝ} (hx : x ∈ L1931Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1931TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1932 -/

def L1932Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1932Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1932Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1932Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1932Cert : NLICert6 := mkRad2Cert L1932Lo L1932Hi L1932Cq L1932Wq

def L1932W : Fin 6 → PInt := rad2W L1932Cert

theorem L1932W_le : ∀ i, (L1932Cert.wq i).toQ ≤ (L1932W i).toQ := rad2W_le _

theorem L1932W_nonneg : ∀ i, 0 ≤ (L1932Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1932Wq i).toQ := by fin_cases i <;> norm_num [L1932Wq, QR.toQ]
  exact h

theorem L1932Shape : L1932Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1932Hlo : ∀ i, ((L1932Lo i).toQ : ℝ) ≤ ((L1932Cq i).toQ : ℝ) := by
  intro i
  have h : (L1932Lo i).toQ ≤ (L1932Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1932Hhi : ∀ i, ((L1932Cq i).toQ : ℝ) ≤ ((L1932Hi i).toQ : ℝ) := by
  intro i
  have h : (L1932Cq i).toQ ≤ (L1932Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1932Hwlo : ∀ i, ((L1932Cq i).toQ : ℝ) - ((L1932Lo i).toQ : ℝ) ≤ ((L1932Wq i).toQ : ℝ) := by
  intro i
  have h : (L1932Cq i).toQ - (L1932Lo i).toQ ≤ (L1932Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1932Hwhi : ∀ i, ((L1932Hi i).toQ : ℝ) - ((L1932Cq i).toQ : ℝ) ≤ ((L1932Wq i).toQ : ℝ) := by
  intro i
  have h : (L1932Hi i).toQ - (L1932Cq i).toQ ≤ (L1932Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1932Ctx : NLCtx L1932Cert :=
  mkCtx L1932Cert L1932Hlo L1932Hhi L1932Hwlo L1932Hwhi

/-- **The packed terminal accepts `L1932`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1932Term : pCheckTerm L1932W L1932Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1932TermPos : ∀ x ∈ L1932Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1932Ctx) L1932W_le L1932W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1932Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1932Shape pshapes_len)
    L1932Shape hpos hfoldPS L1932Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1932Bank {x : Fin 6 → ℝ} (hx : x ∈ L1932Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1932TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1933 -/

def L1933Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1933Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1933Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1933Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1933Cert : NLICert6 := mkRad2Cert L1933Lo L1933Hi L1933Cq L1933Wq

def L1933W : Fin 6 → PInt := rad2W L1933Cert

theorem L1933W_le : ∀ i, (L1933Cert.wq i).toQ ≤ (L1933W i).toQ := rad2W_le _

theorem L1933W_nonneg : ∀ i, 0 ≤ (L1933Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1933Wq i).toQ := by fin_cases i <;> norm_num [L1933Wq, QR.toQ]
  exact h

theorem L1933Shape : L1933Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1933Hlo : ∀ i, ((L1933Lo i).toQ : ℝ) ≤ ((L1933Cq i).toQ : ℝ) := by
  intro i
  have h : (L1933Lo i).toQ ≤ (L1933Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1933Hhi : ∀ i, ((L1933Cq i).toQ : ℝ) ≤ ((L1933Hi i).toQ : ℝ) := by
  intro i
  have h : (L1933Cq i).toQ ≤ (L1933Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1933Hwlo : ∀ i, ((L1933Cq i).toQ : ℝ) - ((L1933Lo i).toQ : ℝ) ≤ ((L1933Wq i).toQ : ℝ) := by
  intro i
  have h : (L1933Cq i).toQ - (L1933Lo i).toQ ≤ (L1933Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1933Hwhi : ∀ i, ((L1933Hi i).toQ : ℝ) - ((L1933Cq i).toQ : ℝ) ≤ ((L1933Wq i).toQ : ℝ) := by
  intro i
  have h : (L1933Hi i).toQ - (L1933Cq i).toQ ≤ (L1933Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1933Ctx : NLCtx L1933Cert :=
  mkCtx L1933Cert L1933Hlo L1933Hhi L1933Hwlo L1933Hwhi

/-- **The packed terminal accepts `L1933`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1933Term : pCheckTerm L1933W L1933Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1933TermPos : ∀ x ∈ L1933Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1933Ctx) L1933W_le L1933W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1933Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1933Shape pshapes_len)
    L1933Shape hpos hfoldPS L1933Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1933Bank {x : Fin 6 → ℝ} (hx : x ∈ L1933Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1933TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1934 -/

def L1934Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1934Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1934Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1934Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1934Cert : NLICert6 := mkRad2Cert L1934Lo L1934Hi L1934Cq L1934Wq

def L1934W : Fin 6 → PInt := rad2W L1934Cert

theorem L1934W_le : ∀ i, (L1934Cert.wq i).toQ ≤ (L1934W i).toQ := rad2W_le _

theorem L1934W_nonneg : ∀ i, 0 ≤ (L1934Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1934Wq i).toQ := by fin_cases i <;> norm_num [L1934Wq, QR.toQ]
  exact h

theorem L1934Shape : L1934Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1934Hlo : ∀ i, ((L1934Lo i).toQ : ℝ) ≤ ((L1934Cq i).toQ : ℝ) := by
  intro i
  have h : (L1934Lo i).toQ ≤ (L1934Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1934Hhi : ∀ i, ((L1934Cq i).toQ : ℝ) ≤ ((L1934Hi i).toQ : ℝ) := by
  intro i
  have h : (L1934Cq i).toQ ≤ (L1934Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1934Hwlo : ∀ i, ((L1934Cq i).toQ : ℝ) - ((L1934Lo i).toQ : ℝ) ≤ ((L1934Wq i).toQ : ℝ) := by
  intro i
  have h : (L1934Cq i).toQ - (L1934Lo i).toQ ≤ (L1934Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1934Hwhi : ∀ i, ((L1934Hi i).toQ : ℝ) - ((L1934Cq i).toQ : ℝ) ≤ ((L1934Wq i).toQ : ℝ) := by
  intro i
  have h : (L1934Hi i).toQ - (L1934Cq i).toQ ≤ (L1934Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1934Ctx : NLCtx L1934Cert :=
  mkCtx L1934Cert L1934Hlo L1934Hhi L1934Hwlo L1934Hwhi

/-- **The packed terminal accepts `L1934`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1934Term : pCheckTerm L1934W L1934Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1934TermPos : ∀ x ∈ L1934Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1934Ctx) L1934W_le L1934W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1934Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1934Shape pshapes_len)
    L1934Shape hpos hfoldPS L1934Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1934Bank {x : Fin 6 → ℝ} (hx : x ∈ L1934Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1934TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1935 -/

def L1935Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1935Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1935Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1935Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1935Cert : NLICert6 := mkRad2Cert L1935Lo L1935Hi L1935Cq L1935Wq

def L1935W : Fin 6 → PInt := rad2W L1935Cert

theorem L1935W_le : ∀ i, (L1935Cert.wq i).toQ ≤ (L1935W i).toQ := rad2W_le _

theorem L1935W_nonneg : ∀ i, 0 ≤ (L1935Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1935Wq i).toQ := by fin_cases i <;> norm_num [L1935Wq, QR.toQ]
  exact h

theorem L1935Shape : L1935Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1935Hlo : ∀ i, ((L1935Lo i).toQ : ℝ) ≤ ((L1935Cq i).toQ : ℝ) := by
  intro i
  have h : (L1935Lo i).toQ ≤ (L1935Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1935Hhi : ∀ i, ((L1935Cq i).toQ : ℝ) ≤ ((L1935Hi i).toQ : ℝ) := by
  intro i
  have h : (L1935Cq i).toQ ≤ (L1935Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1935Hwlo : ∀ i, ((L1935Cq i).toQ : ℝ) - ((L1935Lo i).toQ : ℝ) ≤ ((L1935Wq i).toQ : ℝ) := by
  intro i
  have h : (L1935Cq i).toQ - (L1935Lo i).toQ ≤ (L1935Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1935Hwhi : ∀ i, ((L1935Hi i).toQ : ℝ) - ((L1935Cq i).toQ : ℝ) ≤ ((L1935Wq i).toQ : ℝ) := by
  intro i
  have h : (L1935Hi i).toQ - (L1935Cq i).toQ ≤ (L1935Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1935Ctx : NLCtx L1935Cert :=
  mkCtx L1935Cert L1935Hlo L1935Hhi L1935Hwlo L1935Hwhi

/-- **The packed terminal accepts `L1935`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1935Term : pCheckTerm L1935W L1935Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1935TermPos : ∀ x ∈ L1935Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1935Ctx) L1935W_le L1935W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1935Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1935Shape pshapes_len)
    L1935Shape hpos hfoldPS L1935Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1935Bank {x : Fin 6 → ℝ} (hx : x ∈ L1935Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1935TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
