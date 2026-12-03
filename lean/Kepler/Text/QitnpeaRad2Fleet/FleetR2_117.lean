/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_117 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1872 -/

def L1872Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1872Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1872Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1872Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1872Cert : NLICert6 := mkRad2Cert L1872Lo L1872Hi L1872Cq L1872Wq

def L1872W : Fin 6 → PInt := rad2W L1872Cert

theorem L1872W_le : ∀ i, (L1872Cert.wq i).toQ ≤ (L1872W i).toQ := rad2W_le _

theorem L1872W_nonneg : ∀ i, 0 ≤ (L1872Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1872Wq i).toQ := by fin_cases i <;> norm_num [L1872Wq, QR.toQ]
  exact h

theorem L1872Shape : L1872Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1872Hlo : ∀ i, ((L1872Lo i).toQ : ℝ) ≤ ((L1872Cq i).toQ : ℝ) := by
  intro i
  have h : (L1872Lo i).toQ ≤ (L1872Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1872Hhi : ∀ i, ((L1872Cq i).toQ : ℝ) ≤ ((L1872Hi i).toQ : ℝ) := by
  intro i
  have h : (L1872Cq i).toQ ≤ (L1872Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1872Hwlo : ∀ i, ((L1872Cq i).toQ : ℝ) - ((L1872Lo i).toQ : ℝ) ≤ ((L1872Wq i).toQ : ℝ) := by
  intro i
  have h : (L1872Cq i).toQ - (L1872Lo i).toQ ≤ (L1872Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1872Hwhi : ∀ i, ((L1872Hi i).toQ : ℝ) - ((L1872Cq i).toQ : ℝ) ≤ ((L1872Wq i).toQ : ℝ) := by
  intro i
  have h : (L1872Hi i).toQ - (L1872Cq i).toQ ≤ (L1872Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1872Ctx : NLCtx L1872Cert :=
  mkCtx L1872Cert L1872Hlo L1872Hhi L1872Hwlo L1872Hwhi

/-- **The packed terminal accepts `L1872`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1872Term : pCheckTerm L1872W L1872Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1872TermPos : ∀ x ∈ L1872Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1872Ctx) L1872W_le L1872W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1872Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1872Shape pshapes_len)
    L1872Shape hpos hfoldPS L1872Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1872Bank {x : Fin 6 → ℝ} (hx : x ∈ L1872Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1872TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1873 -/

def L1873Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1873Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1873Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1873Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1873Cert : NLICert6 := mkRad2Cert L1873Lo L1873Hi L1873Cq L1873Wq

def L1873W : Fin 6 → PInt := rad2W L1873Cert

theorem L1873W_le : ∀ i, (L1873Cert.wq i).toQ ≤ (L1873W i).toQ := rad2W_le _

theorem L1873W_nonneg : ∀ i, 0 ≤ (L1873Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1873Wq i).toQ := by fin_cases i <;> norm_num [L1873Wq, QR.toQ]
  exact h

theorem L1873Shape : L1873Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1873Hlo : ∀ i, ((L1873Lo i).toQ : ℝ) ≤ ((L1873Cq i).toQ : ℝ) := by
  intro i
  have h : (L1873Lo i).toQ ≤ (L1873Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1873Hhi : ∀ i, ((L1873Cq i).toQ : ℝ) ≤ ((L1873Hi i).toQ : ℝ) := by
  intro i
  have h : (L1873Cq i).toQ ≤ (L1873Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1873Hwlo : ∀ i, ((L1873Cq i).toQ : ℝ) - ((L1873Lo i).toQ : ℝ) ≤ ((L1873Wq i).toQ : ℝ) := by
  intro i
  have h : (L1873Cq i).toQ - (L1873Lo i).toQ ≤ (L1873Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1873Hwhi : ∀ i, ((L1873Hi i).toQ : ℝ) - ((L1873Cq i).toQ : ℝ) ≤ ((L1873Wq i).toQ : ℝ) := by
  intro i
  have h : (L1873Hi i).toQ - (L1873Cq i).toQ ≤ (L1873Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1873Ctx : NLCtx L1873Cert :=
  mkCtx L1873Cert L1873Hlo L1873Hhi L1873Hwlo L1873Hwhi

/-- **The packed terminal accepts `L1873`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1873Term : pCheckTerm L1873W L1873Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1873TermPos : ∀ x ∈ L1873Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1873Ctx) L1873W_le L1873W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1873Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1873Shape pshapes_len)
    L1873Shape hpos hfoldPS L1873Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1873Bank {x : Fin 6 → ℝ} (hx : x ∈ L1873Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1873TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1874 -/

def L1874Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1874Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1874Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1874Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1874Cert : NLICert6 := mkRad2Cert L1874Lo L1874Hi L1874Cq L1874Wq

def L1874W : Fin 6 → PInt := rad2W L1874Cert

theorem L1874W_le : ∀ i, (L1874Cert.wq i).toQ ≤ (L1874W i).toQ := rad2W_le _

theorem L1874W_nonneg : ∀ i, 0 ≤ (L1874Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1874Wq i).toQ := by fin_cases i <;> norm_num [L1874Wq, QR.toQ]
  exact h

theorem L1874Shape : L1874Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1874Hlo : ∀ i, ((L1874Lo i).toQ : ℝ) ≤ ((L1874Cq i).toQ : ℝ) := by
  intro i
  have h : (L1874Lo i).toQ ≤ (L1874Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1874Hhi : ∀ i, ((L1874Cq i).toQ : ℝ) ≤ ((L1874Hi i).toQ : ℝ) := by
  intro i
  have h : (L1874Cq i).toQ ≤ (L1874Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1874Hwlo : ∀ i, ((L1874Cq i).toQ : ℝ) - ((L1874Lo i).toQ : ℝ) ≤ ((L1874Wq i).toQ : ℝ) := by
  intro i
  have h : (L1874Cq i).toQ - (L1874Lo i).toQ ≤ (L1874Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1874Hwhi : ∀ i, ((L1874Hi i).toQ : ℝ) - ((L1874Cq i).toQ : ℝ) ≤ ((L1874Wq i).toQ : ℝ) := by
  intro i
  have h : (L1874Hi i).toQ - (L1874Cq i).toQ ≤ (L1874Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1874Ctx : NLCtx L1874Cert :=
  mkCtx L1874Cert L1874Hlo L1874Hhi L1874Hwlo L1874Hwhi

/-- **The packed terminal accepts `L1874`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1874Term : pCheckTerm L1874W L1874Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1874TermPos : ∀ x ∈ L1874Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1874Ctx) L1874W_le L1874W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1874Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1874Shape pshapes_len)
    L1874Shape hpos hfoldPS L1874Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1874Bank {x : Fin 6 → ℝ} (hx : x ∈ L1874Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1874TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1875 -/

def L1875Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1875Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1875Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1875Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1875Cert : NLICert6 := mkRad2Cert L1875Lo L1875Hi L1875Cq L1875Wq

def L1875W : Fin 6 → PInt := rad2W L1875Cert

theorem L1875W_le : ∀ i, (L1875Cert.wq i).toQ ≤ (L1875W i).toQ := rad2W_le _

theorem L1875W_nonneg : ∀ i, 0 ≤ (L1875Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1875Wq i).toQ := by fin_cases i <;> norm_num [L1875Wq, QR.toQ]
  exact h

theorem L1875Shape : L1875Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1875Hlo : ∀ i, ((L1875Lo i).toQ : ℝ) ≤ ((L1875Cq i).toQ : ℝ) := by
  intro i
  have h : (L1875Lo i).toQ ≤ (L1875Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1875Hhi : ∀ i, ((L1875Cq i).toQ : ℝ) ≤ ((L1875Hi i).toQ : ℝ) := by
  intro i
  have h : (L1875Cq i).toQ ≤ (L1875Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1875Hwlo : ∀ i, ((L1875Cq i).toQ : ℝ) - ((L1875Lo i).toQ : ℝ) ≤ ((L1875Wq i).toQ : ℝ) := by
  intro i
  have h : (L1875Cq i).toQ - (L1875Lo i).toQ ≤ (L1875Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1875Hwhi : ∀ i, ((L1875Hi i).toQ : ℝ) - ((L1875Cq i).toQ : ℝ) ≤ ((L1875Wq i).toQ : ℝ) := by
  intro i
  have h : (L1875Hi i).toQ - (L1875Cq i).toQ ≤ (L1875Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1875Ctx : NLCtx L1875Cert :=
  mkCtx L1875Cert L1875Hlo L1875Hhi L1875Hwlo L1875Hwhi

/-- **The packed terminal accepts `L1875`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1875Term : pCheckTerm L1875W L1875Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1875TermPos : ∀ x ∈ L1875Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1875Ctx) L1875W_le L1875W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1875Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1875Shape pshapes_len)
    L1875Shape hpos hfoldPS L1875Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1875Bank {x : Fin 6 → ℝ} (hx : x ∈ L1875Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1875TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1876 -/

def L1876Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1876Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1876Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1876Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1876Cert : NLICert6 := mkRad2Cert L1876Lo L1876Hi L1876Cq L1876Wq

def L1876W : Fin 6 → PInt := rad2W L1876Cert

theorem L1876W_le : ∀ i, (L1876Cert.wq i).toQ ≤ (L1876W i).toQ := rad2W_le _

theorem L1876W_nonneg : ∀ i, 0 ≤ (L1876Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1876Wq i).toQ := by fin_cases i <;> norm_num [L1876Wq, QR.toQ]
  exact h

theorem L1876Shape : L1876Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1876Hlo : ∀ i, ((L1876Lo i).toQ : ℝ) ≤ ((L1876Cq i).toQ : ℝ) := by
  intro i
  have h : (L1876Lo i).toQ ≤ (L1876Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1876Hhi : ∀ i, ((L1876Cq i).toQ : ℝ) ≤ ((L1876Hi i).toQ : ℝ) := by
  intro i
  have h : (L1876Cq i).toQ ≤ (L1876Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1876Hwlo : ∀ i, ((L1876Cq i).toQ : ℝ) - ((L1876Lo i).toQ : ℝ) ≤ ((L1876Wq i).toQ : ℝ) := by
  intro i
  have h : (L1876Cq i).toQ - (L1876Lo i).toQ ≤ (L1876Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1876Hwhi : ∀ i, ((L1876Hi i).toQ : ℝ) - ((L1876Cq i).toQ : ℝ) ≤ ((L1876Wq i).toQ : ℝ) := by
  intro i
  have h : (L1876Hi i).toQ - (L1876Cq i).toQ ≤ (L1876Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1876Ctx : NLCtx L1876Cert :=
  mkCtx L1876Cert L1876Hlo L1876Hhi L1876Hwlo L1876Hwhi

/-- **The packed terminal accepts `L1876`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1876Term : pCheckTerm L1876W L1876Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1876TermPos : ∀ x ∈ L1876Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1876Ctx) L1876W_le L1876W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1876Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1876Shape pshapes_len)
    L1876Shape hpos hfoldPS L1876Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1876Bank {x : Fin 6 → ℝ} (hx : x ∈ L1876Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1876TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1877 -/

def L1877Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1877Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1877Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1877Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1877Cert : NLICert6 := mkRad2Cert L1877Lo L1877Hi L1877Cq L1877Wq

def L1877W : Fin 6 → PInt := rad2W L1877Cert

theorem L1877W_le : ∀ i, (L1877Cert.wq i).toQ ≤ (L1877W i).toQ := rad2W_le _

theorem L1877W_nonneg : ∀ i, 0 ≤ (L1877Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1877Wq i).toQ := by fin_cases i <;> norm_num [L1877Wq, QR.toQ]
  exact h

theorem L1877Shape : L1877Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1877Hlo : ∀ i, ((L1877Lo i).toQ : ℝ) ≤ ((L1877Cq i).toQ : ℝ) := by
  intro i
  have h : (L1877Lo i).toQ ≤ (L1877Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1877Hhi : ∀ i, ((L1877Cq i).toQ : ℝ) ≤ ((L1877Hi i).toQ : ℝ) := by
  intro i
  have h : (L1877Cq i).toQ ≤ (L1877Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1877Hwlo : ∀ i, ((L1877Cq i).toQ : ℝ) - ((L1877Lo i).toQ : ℝ) ≤ ((L1877Wq i).toQ : ℝ) := by
  intro i
  have h : (L1877Cq i).toQ - (L1877Lo i).toQ ≤ (L1877Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1877Hwhi : ∀ i, ((L1877Hi i).toQ : ℝ) - ((L1877Cq i).toQ : ℝ) ≤ ((L1877Wq i).toQ : ℝ) := by
  intro i
  have h : (L1877Hi i).toQ - (L1877Cq i).toQ ≤ (L1877Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1877Ctx : NLCtx L1877Cert :=
  mkCtx L1877Cert L1877Hlo L1877Hhi L1877Hwlo L1877Hwhi

/-- **The packed terminal accepts `L1877`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1877Term : pCheckTerm L1877W L1877Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1877TermPos : ∀ x ∈ L1877Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1877Ctx) L1877W_le L1877W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1877Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1877Shape pshapes_len)
    L1877Shape hpos hfoldPS L1877Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1877Bank {x : Fin 6 → ℝ} (hx : x ∈ L1877Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1877TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1878 -/

def L1878Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1878Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1878Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1878Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1878Cert : NLICert6 := mkRad2Cert L1878Lo L1878Hi L1878Cq L1878Wq

def L1878W : Fin 6 → PInt := rad2W L1878Cert

theorem L1878W_le : ∀ i, (L1878Cert.wq i).toQ ≤ (L1878W i).toQ := rad2W_le _

theorem L1878W_nonneg : ∀ i, 0 ≤ (L1878Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1878Wq i).toQ := by fin_cases i <;> norm_num [L1878Wq, QR.toQ]
  exact h

theorem L1878Shape : L1878Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1878Hlo : ∀ i, ((L1878Lo i).toQ : ℝ) ≤ ((L1878Cq i).toQ : ℝ) := by
  intro i
  have h : (L1878Lo i).toQ ≤ (L1878Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1878Hhi : ∀ i, ((L1878Cq i).toQ : ℝ) ≤ ((L1878Hi i).toQ : ℝ) := by
  intro i
  have h : (L1878Cq i).toQ ≤ (L1878Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1878Hwlo : ∀ i, ((L1878Cq i).toQ : ℝ) - ((L1878Lo i).toQ : ℝ) ≤ ((L1878Wq i).toQ : ℝ) := by
  intro i
  have h : (L1878Cq i).toQ - (L1878Lo i).toQ ≤ (L1878Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1878Hwhi : ∀ i, ((L1878Hi i).toQ : ℝ) - ((L1878Cq i).toQ : ℝ) ≤ ((L1878Wq i).toQ : ℝ) := by
  intro i
  have h : (L1878Hi i).toQ - (L1878Cq i).toQ ≤ (L1878Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1878Ctx : NLCtx L1878Cert :=
  mkCtx L1878Cert L1878Hlo L1878Hhi L1878Hwlo L1878Hwhi

/-- **The packed terminal accepts `L1878`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1878Term : pCheckTerm L1878W L1878Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1878TermPos : ∀ x ∈ L1878Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1878Ctx) L1878W_le L1878W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1878Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1878Shape pshapes_len)
    L1878Shape hpos hfoldPS L1878Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1878Bank {x : Fin 6 → ℝ} (hx : x ∈ L1878Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1878TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1879 -/

def L1879Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1879Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1879Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1879Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1879Cert : NLICert6 := mkRad2Cert L1879Lo L1879Hi L1879Cq L1879Wq

def L1879W : Fin 6 → PInt := rad2W L1879Cert

theorem L1879W_le : ∀ i, (L1879Cert.wq i).toQ ≤ (L1879W i).toQ := rad2W_le _

theorem L1879W_nonneg : ∀ i, 0 ≤ (L1879Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1879Wq i).toQ := by fin_cases i <;> norm_num [L1879Wq, QR.toQ]
  exact h

theorem L1879Shape : L1879Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1879Hlo : ∀ i, ((L1879Lo i).toQ : ℝ) ≤ ((L1879Cq i).toQ : ℝ) := by
  intro i
  have h : (L1879Lo i).toQ ≤ (L1879Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1879Hhi : ∀ i, ((L1879Cq i).toQ : ℝ) ≤ ((L1879Hi i).toQ : ℝ) := by
  intro i
  have h : (L1879Cq i).toQ ≤ (L1879Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1879Hwlo : ∀ i, ((L1879Cq i).toQ : ℝ) - ((L1879Lo i).toQ : ℝ) ≤ ((L1879Wq i).toQ : ℝ) := by
  intro i
  have h : (L1879Cq i).toQ - (L1879Lo i).toQ ≤ (L1879Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1879Hwhi : ∀ i, ((L1879Hi i).toQ : ℝ) - ((L1879Cq i).toQ : ℝ) ≤ ((L1879Wq i).toQ : ℝ) := by
  intro i
  have h : (L1879Hi i).toQ - (L1879Cq i).toQ ≤ (L1879Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1879Ctx : NLCtx L1879Cert :=
  mkCtx L1879Cert L1879Hlo L1879Hhi L1879Hwlo L1879Hwhi

/-- **The packed terminal accepts `L1879`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1879Term : pCheckTerm L1879W L1879Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1879TermPos : ∀ x ∈ L1879Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1879Ctx) L1879W_le L1879W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1879Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1879Shape pshapes_len)
    L1879Shape hpos hfoldPS L1879Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1879Bank {x : Fin 6 → ℝ} (hx : x ∈ L1879Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1879TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1880 -/

def L1880Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1880Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1880Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1880Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1880Cert : NLICert6 := mkRad2Cert L1880Lo L1880Hi L1880Cq L1880Wq

def L1880W : Fin 6 → PInt := rad2W L1880Cert

theorem L1880W_le : ∀ i, (L1880Cert.wq i).toQ ≤ (L1880W i).toQ := rad2W_le _

theorem L1880W_nonneg : ∀ i, 0 ≤ (L1880Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1880Wq i).toQ := by fin_cases i <;> norm_num [L1880Wq, QR.toQ]
  exact h

theorem L1880Shape : L1880Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1880Hlo : ∀ i, ((L1880Lo i).toQ : ℝ) ≤ ((L1880Cq i).toQ : ℝ) := by
  intro i
  have h : (L1880Lo i).toQ ≤ (L1880Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1880Hhi : ∀ i, ((L1880Cq i).toQ : ℝ) ≤ ((L1880Hi i).toQ : ℝ) := by
  intro i
  have h : (L1880Cq i).toQ ≤ (L1880Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1880Hwlo : ∀ i, ((L1880Cq i).toQ : ℝ) - ((L1880Lo i).toQ : ℝ) ≤ ((L1880Wq i).toQ : ℝ) := by
  intro i
  have h : (L1880Cq i).toQ - (L1880Lo i).toQ ≤ (L1880Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1880Hwhi : ∀ i, ((L1880Hi i).toQ : ℝ) - ((L1880Cq i).toQ : ℝ) ≤ ((L1880Wq i).toQ : ℝ) := by
  intro i
  have h : (L1880Hi i).toQ - (L1880Cq i).toQ ≤ (L1880Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1880Ctx : NLCtx L1880Cert :=
  mkCtx L1880Cert L1880Hlo L1880Hhi L1880Hwlo L1880Hwhi

/-- **The packed terminal accepts `L1880`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1880Term : pCheckTerm L1880W L1880Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1880TermPos : ∀ x ∈ L1880Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1880Ctx) L1880W_le L1880W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1880Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1880Shape pshapes_len)
    L1880Shape hpos hfoldPS L1880Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1880Bank {x : Fin 6 → ℝ} (hx : x ∈ L1880Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1880TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1881 -/

def L1881Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1881Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1881Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1881Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1881Cert : NLICert6 := mkRad2Cert L1881Lo L1881Hi L1881Cq L1881Wq

def L1881W : Fin 6 → PInt := rad2W L1881Cert

theorem L1881W_le : ∀ i, (L1881Cert.wq i).toQ ≤ (L1881W i).toQ := rad2W_le _

theorem L1881W_nonneg : ∀ i, 0 ≤ (L1881Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1881Wq i).toQ := by fin_cases i <;> norm_num [L1881Wq, QR.toQ]
  exact h

theorem L1881Shape : L1881Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1881Hlo : ∀ i, ((L1881Lo i).toQ : ℝ) ≤ ((L1881Cq i).toQ : ℝ) := by
  intro i
  have h : (L1881Lo i).toQ ≤ (L1881Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1881Hhi : ∀ i, ((L1881Cq i).toQ : ℝ) ≤ ((L1881Hi i).toQ : ℝ) := by
  intro i
  have h : (L1881Cq i).toQ ≤ (L1881Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1881Hwlo : ∀ i, ((L1881Cq i).toQ : ℝ) - ((L1881Lo i).toQ : ℝ) ≤ ((L1881Wq i).toQ : ℝ) := by
  intro i
  have h : (L1881Cq i).toQ - (L1881Lo i).toQ ≤ (L1881Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1881Hwhi : ∀ i, ((L1881Hi i).toQ : ℝ) - ((L1881Cq i).toQ : ℝ) ≤ ((L1881Wq i).toQ : ℝ) := by
  intro i
  have h : (L1881Hi i).toQ - (L1881Cq i).toQ ≤ (L1881Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1881Ctx : NLCtx L1881Cert :=
  mkCtx L1881Cert L1881Hlo L1881Hhi L1881Hwlo L1881Hwhi

/-- **The packed terminal accepts `L1881`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1881Term : pCheckTerm L1881W L1881Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1881TermPos : ∀ x ∈ L1881Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1881Ctx) L1881W_le L1881W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1881Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1881Shape pshapes_len)
    L1881Shape hpos hfoldPS L1881Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1881Bank {x : Fin 6 → ℝ} (hx : x ∈ L1881Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1881TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1882 -/

def L1882Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1882Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1882Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1882Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1882Cert : NLICert6 := mkRad2Cert L1882Lo L1882Hi L1882Cq L1882Wq

def L1882W : Fin 6 → PInt := rad2W L1882Cert

theorem L1882W_le : ∀ i, (L1882Cert.wq i).toQ ≤ (L1882W i).toQ := rad2W_le _

theorem L1882W_nonneg : ∀ i, 0 ≤ (L1882Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1882Wq i).toQ := by fin_cases i <;> norm_num [L1882Wq, QR.toQ]
  exact h

theorem L1882Shape : L1882Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1882Hlo : ∀ i, ((L1882Lo i).toQ : ℝ) ≤ ((L1882Cq i).toQ : ℝ) := by
  intro i
  have h : (L1882Lo i).toQ ≤ (L1882Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1882Hhi : ∀ i, ((L1882Cq i).toQ : ℝ) ≤ ((L1882Hi i).toQ : ℝ) := by
  intro i
  have h : (L1882Cq i).toQ ≤ (L1882Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1882Hwlo : ∀ i, ((L1882Cq i).toQ : ℝ) - ((L1882Lo i).toQ : ℝ) ≤ ((L1882Wq i).toQ : ℝ) := by
  intro i
  have h : (L1882Cq i).toQ - (L1882Lo i).toQ ≤ (L1882Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1882Hwhi : ∀ i, ((L1882Hi i).toQ : ℝ) - ((L1882Cq i).toQ : ℝ) ≤ ((L1882Wq i).toQ : ℝ) := by
  intro i
  have h : (L1882Hi i).toQ - (L1882Cq i).toQ ≤ (L1882Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1882Ctx : NLCtx L1882Cert :=
  mkCtx L1882Cert L1882Hlo L1882Hhi L1882Hwlo L1882Hwhi

/-- **The packed terminal accepts `L1882`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1882Term : pCheckTerm L1882W L1882Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1882TermPos : ∀ x ∈ L1882Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1882Ctx) L1882W_le L1882W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1882Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1882Shape pshapes_len)
    L1882Shape hpos hfoldPS L1882Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1882Bank {x : Fin 6 → ℝ} (hx : x ∈ L1882Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1882TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1883 -/

def L1883Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1883Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1883Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1883Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1883Cert : NLICert6 := mkRad2Cert L1883Lo L1883Hi L1883Cq L1883Wq

def L1883W : Fin 6 → PInt := rad2W L1883Cert

theorem L1883W_le : ∀ i, (L1883Cert.wq i).toQ ≤ (L1883W i).toQ := rad2W_le _

theorem L1883W_nonneg : ∀ i, 0 ≤ (L1883Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1883Wq i).toQ := by fin_cases i <;> norm_num [L1883Wq, QR.toQ]
  exact h

theorem L1883Shape : L1883Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1883Hlo : ∀ i, ((L1883Lo i).toQ : ℝ) ≤ ((L1883Cq i).toQ : ℝ) := by
  intro i
  have h : (L1883Lo i).toQ ≤ (L1883Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1883Hhi : ∀ i, ((L1883Cq i).toQ : ℝ) ≤ ((L1883Hi i).toQ : ℝ) := by
  intro i
  have h : (L1883Cq i).toQ ≤ (L1883Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1883Hwlo : ∀ i, ((L1883Cq i).toQ : ℝ) - ((L1883Lo i).toQ : ℝ) ≤ ((L1883Wq i).toQ : ℝ) := by
  intro i
  have h : (L1883Cq i).toQ - (L1883Lo i).toQ ≤ (L1883Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1883Hwhi : ∀ i, ((L1883Hi i).toQ : ℝ) - ((L1883Cq i).toQ : ℝ) ≤ ((L1883Wq i).toQ : ℝ) := by
  intro i
  have h : (L1883Hi i).toQ - (L1883Cq i).toQ ≤ (L1883Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1883Ctx : NLCtx L1883Cert :=
  mkCtx L1883Cert L1883Hlo L1883Hhi L1883Hwlo L1883Hwhi

/-- **The packed terminal accepts `L1883`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1883Term : pCheckTerm L1883W L1883Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1883TermPos : ∀ x ∈ L1883Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1883Ctx) L1883W_le L1883W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1883Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1883Shape pshapes_len)
    L1883Shape hpos hfoldPS L1883Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1883Bank {x : Fin 6 → ℝ} (hx : x ∈ L1883Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1883TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1884 -/

def L1884Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1884Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1884Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1884Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1884Cert : NLICert6 := mkRad2Cert L1884Lo L1884Hi L1884Cq L1884Wq

def L1884W : Fin 6 → PInt := rad2W L1884Cert

theorem L1884W_le : ∀ i, (L1884Cert.wq i).toQ ≤ (L1884W i).toQ := rad2W_le _

theorem L1884W_nonneg : ∀ i, 0 ≤ (L1884Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1884Wq i).toQ := by fin_cases i <;> norm_num [L1884Wq, QR.toQ]
  exact h

theorem L1884Shape : L1884Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1884Hlo : ∀ i, ((L1884Lo i).toQ : ℝ) ≤ ((L1884Cq i).toQ : ℝ) := by
  intro i
  have h : (L1884Lo i).toQ ≤ (L1884Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1884Hhi : ∀ i, ((L1884Cq i).toQ : ℝ) ≤ ((L1884Hi i).toQ : ℝ) := by
  intro i
  have h : (L1884Cq i).toQ ≤ (L1884Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1884Hwlo : ∀ i, ((L1884Cq i).toQ : ℝ) - ((L1884Lo i).toQ : ℝ) ≤ ((L1884Wq i).toQ : ℝ) := by
  intro i
  have h : (L1884Cq i).toQ - (L1884Lo i).toQ ≤ (L1884Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1884Hwhi : ∀ i, ((L1884Hi i).toQ : ℝ) - ((L1884Cq i).toQ : ℝ) ≤ ((L1884Wq i).toQ : ℝ) := by
  intro i
  have h : (L1884Hi i).toQ - (L1884Cq i).toQ ≤ (L1884Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1884Ctx : NLCtx L1884Cert :=
  mkCtx L1884Cert L1884Hlo L1884Hhi L1884Hwlo L1884Hwhi

/-- **The packed terminal accepts `L1884`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1884Term : pCheckTerm L1884W L1884Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1884TermPos : ∀ x ∈ L1884Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1884Ctx) L1884W_le L1884W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1884Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1884Shape pshapes_len)
    L1884Shape hpos hfoldPS L1884Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1884Bank {x : Fin 6 → ℝ} (hx : x ∈ L1884Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1884TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1885 -/

def L1885Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1885Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1885Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1885Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1885Cert : NLICert6 := mkRad2Cert L1885Lo L1885Hi L1885Cq L1885Wq

def L1885W : Fin 6 → PInt := rad2W L1885Cert

theorem L1885W_le : ∀ i, (L1885Cert.wq i).toQ ≤ (L1885W i).toQ := rad2W_le _

theorem L1885W_nonneg : ∀ i, 0 ≤ (L1885Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1885Wq i).toQ := by fin_cases i <;> norm_num [L1885Wq, QR.toQ]
  exact h

theorem L1885Shape : L1885Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1885Hlo : ∀ i, ((L1885Lo i).toQ : ℝ) ≤ ((L1885Cq i).toQ : ℝ) := by
  intro i
  have h : (L1885Lo i).toQ ≤ (L1885Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1885Hhi : ∀ i, ((L1885Cq i).toQ : ℝ) ≤ ((L1885Hi i).toQ : ℝ) := by
  intro i
  have h : (L1885Cq i).toQ ≤ (L1885Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1885Hwlo : ∀ i, ((L1885Cq i).toQ : ℝ) - ((L1885Lo i).toQ : ℝ) ≤ ((L1885Wq i).toQ : ℝ) := by
  intro i
  have h : (L1885Cq i).toQ - (L1885Lo i).toQ ≤ (L1885Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1885Hwhi : ∀ i, ((L1885Hi i).toQ : ℝ) - ((L1885Cq i).toQ : ℝ) ≤ ((L1885Wq i).toQ : ℝ) := by
  intro i
  have h : (L1885Hi i).toQ - (L1885Cq i).toQ ≤ (L1885Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1885Ctx : NLCtx L1885Cert :=
  mkCtx L1885Cert L1885Hlo L1885Hhi L1885Hwlo L1885Hwhi

/-- **The packed terminal accepts `L1885`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1885Term : pCheckTerm L1885W L1885Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1885TermPos : ∀ x ∈ L1885Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1885Ctx) L1885W_le L1885W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1885Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1885Shape pshapes_len)
    L1885Shape hpos hfoldPS L1885Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1885Bank {x : Fin 6 → ℝ} (hx : x ∈ L1885Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1885TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1886 -/

def L1886Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1886Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1886Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1886Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1886Cert : NLICert6 := mkRad2Cert L1886Lo L1886Hi L1886Cq L1886Wq

def L1886W : Fin 6 → PInt := rad2W L1886Cert

theorem L1886W_le : ∀ i, (L1886Cert.wq i).toQ ≤ (L1886W i).toQ := rad2W_le _

theorem L1886W_nonneg : ∀ i, 0 ≤ (L1886Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1886Wq i).toQ := by fin_cases i <;> norm_num [L1886Wq, QR.toQ]
  exact h

theorem L1886Shape : L1886Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1886Hlo : ∀ i, ((L1886Lo i).toQ : ℝ) ≤ ((L1886Cq i).toQ : ℝ) := by
  intro i
  have h : (L1886Lo i).toQ ≤ (L1886Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1886Hhi : ∀ i, ((L1886Cq i).toQ : ℝ) ≤ ((L1886Hi i).toQ : ℝ) := by
  intro i
  have h : (L1886Cq i).toQ ≤ (L1886Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1886Hwlo : ∀ i, ((L1886Cq i).toQ : ℝ) - ((L1886Lo i).toQ : ℝ) ≤ ((L1886Wq i).toQ : ℝ) := by
  intro i
  have h : (L1886Cq i).toQ - (L1886Lo i).toQ ≤ (L1886Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1886Hwhi : ∀ i, ((L1886Hi i).toQ : ℝ) - ((L1886Cq i).toQ : ℝ) ≤ ((L1886Wq i).toQ : ℝ) := by
  intro i
  have h : (L1886Hi i).toQ - (L1886Cq i).toQ ≤ (L1886Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1886Ctx : NLCtx L1886Cert :=
  mkCtx L1886Cert L1886Hlo L1886Hhi L1886Hwlo L1886Hwhi

/-- **The packed terminal accepts `L1886`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1886Term : pCheckTerm L1886W L1886Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1886TermPos : ∀ x ∈ L1886Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1886Ctx) L1886W_le L1886W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1886Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1886Shape pshapes_len)
    L1886Shape hpos hfoldPS L1886Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1886Bank {x : Fin 6 → ℝ} (hx : x ∈ L1886Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1886TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1887 -/

def L1887Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1887Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1887Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1887Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1887Cert : NLICert6 := mkRad2Cert L1887Lo L1887Hi L1887Cq L1887Wq

def L1887W : Fin 6 → PInt := rad2W L1887Cert

theorem L1887W_le : ∀ i, (L1887Cert.wq i).toQ ≤ (L1887W i).toQ := rad2W_le _

theorem L1887W_nonneg : ∀ i, 0 ≤ (L1887Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1887Wq i).toQ := by fin_cases i <;> norm_num [L1887Wq, QR.toQ]
  exact h

theorem L1887Shape : L1887Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1887Hlo : ∀ i, ((L1887Lo i).toQ : ℝ) ≤ ((L1887Cq i).toQ : ℝ) := by
  intro i
  have h : (L1887Lo i).toQ ≤ (L1887Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1887Hhi : ∀ i, ((L1887Cq i).toQ : ℝ) ≤ ((L1887Hi i).toQ : ℝ) := by
  intro i
  have h : (L1887Cq i).toQ ≤ (L1887Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1887Hwlo : ∀ i, ((L1887Cq i).toQ : ℝ) - ((L1887Lo i).toQ : ℝ) ≤ ((L1887Wq i).toQ : ℝ) := by
  intro i
  have h : (L1887Cq i).toQ - (L1887Lo i).toQ ≤ (L1887Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1887Hwhi : ∀ i, ((L1887Hi i).toQ : ℝ) - ((L1887Cq i).toQ : ℝ) ≤ ((L1887Wq i).toQ : ℝ) := by
  intro i
  have h : (L1887Hi i).toQ - (L1887Cq i).toQ ≤ (L1887Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1887Ctx : NLCtx L1887Cert :=
  mkCtx L1887Cert L1887Hlo L1887Hhi L1887Hwlo L1887Hwhi

/-- **The packed terminal accepts `L1887`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1887Term : pCheckTerm L1887W L1887Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1887TermPos : ∀ x ∈ L1887Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1887Ctx) L1887W_le L1887W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1887Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1887Shape pshapes_len)
    L1887Shape hpos hfoldPS L1887Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1887Bank {x : Fin 6 → ℝ} (hx : x ∈ L1887Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1887TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
