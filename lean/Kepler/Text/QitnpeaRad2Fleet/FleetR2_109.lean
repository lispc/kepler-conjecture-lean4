/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_109 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1744 -/

def L1744Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1744Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1744Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1744Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1744Cert : NLICert6 := mkRad2Cert L1744Lo L1744Hi L1744Cq L1744Wq

def L1744W : Fin 6 → PInt := rad2W L1744Cert

theorem L1744W_le : ∀ i, (L1744Cert.wq i).toQ ≤ (L1744W i).toQ := rad2W_le _

theorem L1744W_nonneg : ∀ i, 0 ≤ (L1744Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1744Wq i).toQ := by fin_cases i <;> norm_num [L1744Wq, QR.toQ]
  exact h

theorem L1744Shape : L1744Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1744Hlo : ∀ i, ((L1744Lo i).toQ : ℝ) ≤ ((L1744Cq i).toQ : ℝ) := by
  intro i
  have h : (L1744Lo i).toQ ≤ (L1744Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1744Hhi : ∀ i, ((L1744Cq i).toQ : ℝ) ≤ ((L1744Hi i).toQ : ℝ) := by
  intro i
  have h : (L1744Cq i).toQ ≤ (L1744Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1744Hwlo : ∀ i, ((L1744Cq i).toQ : ℝ) - ((L1744Lo i).toQ : ℝ) ≤ ((L1744Wq i).toQ : ℝ) := by
  intro i
  have h : (L1744Cq i).toQ - (L1744Lo i).toQ ≤ (L1744Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1744Hwhi : ∀ i, ((L1744Hi i).toQ : ℝ) - ((L1744Cq i).toQ : ℝ) ≤ ((L1744Wq i).toQ : ℝ) := by
  intro i
  have h : (L1744Hi i).toQ - (L1744Cq i).toQ ≤ (L1744Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1744Ctx : NLCtx L1744Cert :=
  mkCtx L1744Cert L1744Hlo L1744Hhi L1744Hwlo L1744Hwhi

/-- **The packed terminal accepts `L1744`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1744Term : pCheckTerm L1744W L1744Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1744TermPos : ∀ x ∈ L1744Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1744Ctx) L1744W_le L1744W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1744Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1744Shape pshapes_len)
    L1744Shape hpos hfoldPS L1744Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1744Bank {x : Fin 6 → ℝ} (hx : x ∈ L1744Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1744TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1745 -/

def L1745Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1745Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1745Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1745Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1745Cert : NLICert6 := mkRad2Cert L1745Lo L1745Hi L1745Cq L1745Wq

def L1745W : Fin 6 → PInt := rad2W L1745Cert

theorem L1745W_le : ∀ i, (L1745Cert.wq i).toQ ≤ (L1745W i).toQ := rad2W_le _

theorem L1745W_nonneg : ∀ i, 0 ≤ (L1745Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1745Wq i).toQ := by fin_cases i <;> norm_num [L1745Wq, QR.toQ]
  exact h

theorem L1745Shape : L1745Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1745Hlo : ∀ i, ((L1745Lo i).toQ : ℝ) ≤ ((L1745Cq i).toQ : ℝ) := by
  intro i
  have h : (L1745Lo i).toQ ≤ (L1745Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1745Hhi : ∀ i, ((L1745Cq i).toQ : ℝ) ≤ ((L1745Hi i).toQ : ℝ) := by
  intro i
  have h : (L1745Cq i).toQ ≤ (L1745Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1745Hwlo : ∀ i, ((L1745Cq i).toQ : ℝ) - ((L1745Lo i).toQ : ℝ) ≤ ((L1745Wq i).toQ : ℝ) := by
  intro i
  have h : (L1745Cq i).toQ - (L1745Lo i).toQ ≤ (L1745Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1745Hwhi : ∀ i, ((L1745Hi i).toQ : ℝ) - ((L1745Cq i).toQ : ℝ) ≤ ((L1745Wq i).toQ : ℝ) := by
  intro i
  have h : (L1745Hi i).toQ - (L1745Cq i).toQ ≤ (L1745Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1745Ctx : NLCtx L1745Cert :=
  mkCtx L1745Cert L1745Hlo L1745Hhi L1745Hwlo L1745Hwhi

/-- **The packed terminal accepts `L1745`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1745Term : pCheckTerm L1745W L1745Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1745TermPos : ∀ x ∈ L1745Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1745Ctx) L1745W_le L1745W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1745Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1745Shape pshapes_len)
    L1745Shape hpos hfoldPS L1745Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1745Bank {x : Fin 6 → ℝ} (hx : x ∈ L1745Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1745TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1746 -/

def L1746Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1746Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1746Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1746Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1746Cert : NLICert6 := mkRad2Cert L1746Lo L1746Hi L1746Cq L1746Wq

def L1746W : Fin 6 → PInt := rad2W L1746Cert

theorem L1746W_le : ∀ i, (L1746Cert.wq i).toQ ≤ (L1746W i).toQ := rad2W_le _

theorem L1746W_nonneg : ∀ i, 0 ≤ (L1746Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1746Wq i).toQ := by fin_cases i <;> norm_num [L1746Wq, QR.toQ]
  exact h

theorem L1746Shape : L1746Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1746Hlo : ∀ i, ((L1746Lo i).toQ : ℝ) ≤ ((L1746Cq i).toQ : ℝ) := by
  intro i
  have h : (L1746Lo i).toQ ≤ (L1746Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1746Hhi : ∀ i, ((L1746Cq i).toQ : ℝ) ≤ ((L1746Hi i).toQ : ℝ) := by
  intro i
  have h : (L1746Cq i).toQ ≤ (L1746Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1746Hwlo : ∀ i, ((L1746Cq i).toQ : ℝ) - ((L1746Lo i).toQ : ℝ) ≤ ((L1746Wq i).toQ : ℝ) := by
  intro i
  have h : (L1746Cq i).toQ - (L1746Lo i).toQ ≤ (L1746Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1746Hwhi : ∀ i, ((L1746Hi i).toQ : ℝ) - ((L1746Cq i).toQ : ℝ) ≤ ((L1746Wq i).toQ : ℝ) := by
  intro i
  have h : (L1746Hi i).toQ - (L1746Cq i).toQ ≤ (L1746Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1746Ctx : NLCtx L1746Cert :=
  mkCtx L1746Cert L1746Hlo L1746Hhi L1746Hwlo L1746Hwhi

/-- **The packed terminal accepts `L1746`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1746Term : pCheckTerm L1746W L1746Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1746TermPos : ∀ x ∈ L1746Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1746Ctx) L1746W_le L1746W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1746Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1746Shape pshapes_len)
    L1746Shape hpos hfoldPS L1746Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1746Bank {x : Fin 6 → ℝ} (hx : x ∈ L1746Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1746TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1747 -/

def L1747Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1747Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1747Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1747Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1747Cert : NLICert6 := mkRad2Cert L1747Lo L1747Hi L1747Cq L1747Wq

def L1747W : Fin 6 → PInt := rad2W L1747Cert

theorem L1747W_le : ∀ i, (L1747Cert.wq i).toQ ≤ (L1747W i).toQ := rad2W_le _

theorem L1747W_nonneg : ∀ i, 0 ≤ (L1747Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1747Wq i).toQ := by fin_cases i <;> norm_num [L1747Wq, QR.toQ]
  exact h

theorem L1747Shape : L1747Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1747Hlo : ∀ i, ((L1747Lo i).toQ : ℝ) ≤ ((L1747Cq i).toQ : ℝ) := by
  intro i
  have h : (L1747Lo i).toQ ≤ (L1747Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1747Hhi : ∀ i, ((L1747Cq i).toQ : ℝ) ≤ ((L1747Hi i).toQ : ℝ) := by
  intro i
  have h : (L1747Cq i).toQ ≤ (L1747Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1747Hwlo : ∀ i, ((L1747Cq i).toQ : ℝ) - ((L1747Lo i).toQ : ℝ) ≤ ((L1747Wq i).toQ : ℝ) := by
  intro i
  have h : (L1747Cq i).toQ - (L1747Lo i).toQ ≤ (L1747Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1747Hwhi : ∀ i, ((L1747Hi i).toQ : ℝ) - ((L1747Cq i).toQ : ℝ) ≤ ((L1747Wq i).toQ : ℝ) := by
  intro i
  have h : (L1747Hi i).toQ - (L1747Cq i).toQ ≤ (L1747Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1747Ctx : NLCtx L1747Cert :=
  mkCtx L1747Cert L1747Hlo L1747Hhi L1747Hwlo L1747Hwhi

/-- **The packed terminal accepts `L1747`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1747Term : pCheckTerm L1747W L1747Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1747TermPos : ∀ x ∈ L1747Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1747Ctx) L1747W_le L1747W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1747Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1747Shape pshapes_len)
    L1747Shape hpos hfoldPS L1747Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1747Bank {x : Fin 6 → ℝ} (hx : x ∈ L1747Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1747TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1748 -/

def L1748Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1748Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1748Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1748Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1748Cert : NLICert6 := mkRad2Cert L1748Lo L1748Hi L1748Cq L1748Wq

def L1748W : Fin 6 → PInt := rad2W L1748Cert

theorem L1748W_le : ∀ i, (L1748Cert.wq i).toQ ≤ (L1748W i).toQ := rad2W_le _

theorem L1748W_nonneg : ∀ i, 0 ≤ (L1748Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1748Wq i).toQ := by fin_cases i <;> norm_num [L1748Wq, QR.toQ]
  exact h

theorem L1748Shape : L1748Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1748Hlo : ∀ i, ((L1748Lo i).toQ : ℝ) ≤ ((L1748Cq i).toQ : ℝ) := by
  intro i
  have h : (L1748Lo i).toQ ≤ (L1748Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1748Hhi : ∀ i, ((L1748Cq i).toQ : ℝ) ≤ ((L1748Hi i).toQ : ℝ) := by
  intro i
  have h : (L1748Cq i).toQ ≤ (L1748Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1748Hwlo : ∀ i, ((L1748Cq i).toQ : ℝ) - ((L1748Lo i).toQ : ℝ) ≤ ((L1748Wq i).toQ : ℝ) := by
  intro i
  have h : (L1748Cq i).toQ - (L1748Lo i).toQ ≤ (L1748Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1748Hwhi : ∀ i, ((L1748Hi i).toQ : ℝ) - ((L1748Cq i).toQ : ℝ) ≤ ((L1748Wq i).toQ : ℝ) := by
  intro i
  have h : (L1748Hi i).toQ - (L1748Cq i).toQ ≤ (L1748Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1748Ctx : NLCtx L1748Cert :=
  mkCtx L1748Cert L1748Hlo L1748Hhi L1748Hwlo L1748Hwhi

/-- **The packed terminal accepts `L1748`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1748Term : pCheckTerm L1748W L1748Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1748TermPos : ∀ x ∈ L1748Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1748Ctx) L1748W_le L1748W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1748Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1748Shape pshapes_len)
    L1748Shape hpos hfoldPS L1748Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1748Bank {x : Fin 6 → ℝ} (hx : x ∈ L1748Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1748TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1749 -/

def L1749Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1749Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1749Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1749Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1749Cert : NLICert6 := mkRad2Cert L1749Lo L1749Hi L1749Cq L1749Wq

def L1749W : Fin 6 → PInt := rad2W L1749Cert

theorem L1749W_le : ∀ i, (L1749Cert.wq i).toQ ≤ (L1749W i).toQ := rad2W_le _

theorem L1749W_nonneg : ∀ i, 0 ≤ (L1749Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1749Wq i).toQ := by fin_cases i <;> norm_num [L1749Wq, QR.toQ]
  exact h

theorem L1749Shape : L1749Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1749Hlo : ∀ i, ((L1749Lo i).toQ : ℝ) ≤ ((L1749Cq i).toQ : ℝ) := by
  intro i
  have h : (L1749Lo i).toQ ≤ (L1749Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1749Hhi : ∀ i, ((L1749Cq i).toQ : ℝ) ≤ ((L1749Hi i).toQ : ℝ) := by
  intro i
  have h : (L1749Cq i).toQ ≤ (L1749Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1749Hwlo : ∀ i, ((L1749Cq i).toQ : ℝ) - ((L1749Lo i).toQ : ℝ) ≤ ((L1749Wq i).toQ : ℝ) := by
  intro i
  have h : (L1749Cq i).toQ - (L1749Lo i).toQ ≤ (L1749Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1749Hwhi : ∀ i, ((L1749Hi i).toQ : ℝ) - ((L1749Cq i).toQ : ℝ) ≤ ((L1749Wq i).toQ : ℝ) := by
  intro i
  have h : (L1749Hi i).toQ - (L1749Cq i).toQ ≤ (L1749Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1749Ctx : NLCtx L1749Cert :=
  mkCtx L1749Cert L1749Hlo L1749Hhi L1749Hwlo L1749Hwhi

/-- **The packed terminal accepts `L1749`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1749Term : pCheckTerm L1749W L1749Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1749TermPos : ∀ x ∈ L1749Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1749Ctx) L1749W_le L1749W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1749Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1749Shape pshapes_len)
    L1749Shape hpos hfoldPS L1749Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1749Bank {x : Fin 6 → ℝ} (hx : x ∈ L1749Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1749TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1750 -/

def L1750Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1750Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1750Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1750Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1750Cert : NLICert6 := mkRad2Cert L1750Lo L1750Hi L1750Cq L1750Wq

def L1750W : Fin 6 → PInt := rad2W L1750Cert

theorem L1750W_le : ∀ i, (L1750Cert.wq i).toQ ≤ (L1750W i).toQ := rad2W_le _

theorem L1750W_nonneg : ∀ i, 0 ≤ (L1750Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1750Wq i).toQ := by fin_cases i <;> norm_num [L1750Wq, QR.toQ]
  exact h

theorem L1750Shape : L1750Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1750Hlo : ∀ i, ((L1750Lo i).toQ : ℝ) ≤ ((L1750Cq i).toQ : ℝ) := by
  intro i
  have h : (L1750Lo i).toQ ≤ (L1750Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1750Hhi : ∀ i, ((L1750Cq i).toQ : ℝ) ≤ ((L1750Hi i).toQ : ℝ) := by
  intro i
  have h : (L1750Cq i).toQ ≤ (L1750Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1750Hwlo : ∀ i, ((L1750Cq i).toQ : ℝ) - ((L1750Lo i).toQ : ℝ) ≤ ((L1750Wq i).toQ : ℝ) := by
  intro i
  have h : (L1750Cq i).toQ - (L1750Lo i).toQ ≤ (L1750Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1750Hwhi : ∀ i, ((L1750Hi i).toQ : ℝ) - ((L1750Cq i).toQ : ℝ) ≤ ((L1750Wq i).toQ : ℝ) := by
  intro i
  have h : (L1750Hi i).toQ - (L1750Cq i).toQ ≤ (L1750Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1750Ctx : NLCtx L1750Cert :=
  mkCtx L1750Cert L1750Hlo L1750Hhi L1750Hwlo L1750Hwhi

/-- **The packed terminal accepts `L1750`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1750Term : pCheckTerm L1750W L1750Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1750TermPos : ∀ x ∈ L1750Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1750Ctx) L1750W_le L1750W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1750Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1750Shape pshapes_len)
    L1750Shape hpos hfoldPS L1750Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1750Bank {x : Fin 6 → ℝ} (hx : x ∈ L1750Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1750TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1751 -/

def L1751Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1751Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1751Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1751Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1751Cert : NLICert6 := mkRad2Cert L1751Lo L1751Hi L1751Cq L1751Wq

def L1751W : Fin 6 → PInt := rad2W L1751Cert

theorem L1751W_le : ∀ i, (L1751Cert.wq i).toQ ≤ (L1751W i).toQ := rad2W_le _

theorem L1751W_nonneg : ∀ i, 0 ≤ (L1751Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1751Wq i).toQ := by fin_cases i <;> norm_num [L1751Wq, QR.toQ]
  exact h

theorem L1751Shape : L1751Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1751Hlo : ∀ i, ((L1751Lo i).toQ : ℝ) ≤ ((L1751Cq i).toQ : ℝ) := by
  intro i
  have h : (L1751Lo i).toQ ≤ (L1751Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1751Hhi : ∀ i, ((L1751Cq i).toQ : ℝ) ≤ ((L1751Hi i).toQ : ℝ) := by
  intro i
  have h : (L1751Cq i).toQ ≤ (L1751Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1751Hwlo : ∀ i, ((L1751Cq i).toQ : ℝ) - ((L1751Lo i).toQ : ℝ) ≤ ((L1751Wq i).toQ : ℝ) := by
  intro i
  have h : (L1751Cq i).toQ - (L1751Lo i).toQ ≤ (L1751Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1751Hwhi : ∀ i, ((L1751Hi i).toQ : ℝ) - ((L1751Cq i).toQ : ℝ) ≤ ((L1751Wq i).toQ : ℝ) := by
  intro i
  have h : (L1751Hi i).toQ - (L1751Cq i).toQ ≤ (L1751Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1751Ctx : NLCtx L1751Cert :=
  mkCtx L1751Cert L1751Hlo L1751Hhi L1751Hwlo L1751Hwhi

/-- **The packed terminal accepts `L1751`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1751Term : pCheckTerm L1751W L1751Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1751TermPos : ∀ x ∈ L1751Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1751Ctx) L1751W_le L1751W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1751Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1751Shape pshapes_len)
    L1751Shape hpos hfoldPS L1751Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1751Bank {x : Fin 6 → ℝ} (hx : x ∈ L1751Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1751TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1752 -/

def L1752Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1752Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1752Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1752Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1752Cert : NLICert6 := mkRad2Cert L1752Lo L1752Hi L1752Cq L1752Wq

def L1752W : Fin 6 → PInt := rad2W L1752Cert

theorem L1752W_le : ∀ i, (L1752Cert.wq i).toQ ≤ (L1752W i).toQ := rad2W_le _

theorem L1752W_nonneg : ∀ i, 0 ≤ (L1752Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1752Wq i).toQ := by fin_cases i <;> norm_num [L1752Wq, QR.toQ]
  exact h

theorem L1752Shape : L1752Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1752Hlo : ∀ i, ((L1752Lo i).toQ : ℝ) ≤ ((L1752Cq i).toQ : ℝ) := by
  intro i
  have h : (L1752Lo i).toQ ≤ (L1752Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1752Hhi : ∀ i, ((L1752Cq i).toQ : ℝ) ≤ ((L1752Hi i).toQ : ℝ) := by
  intro i
  have h : (L1752Cq i).toQ ≤ (L1752Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1752Hwlo : ∀ i, ((L1752Cq i).toQ : ℝ) - ((L1752Lo i).toQ : ℝ) ≤ ((L1752Wq i).toQ : ℝ) := by
  intro i
  have h : (L1752Cq i).toQ - (L1752Lo i).toQ ≤ (L1752Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1752Hwhi : ∀ i, ((L1752Hi i).toQ : ℝ) - ((L1752Cq i).toQ : ℝ) ≤ ((L1752Wq i).toQ : ℝ) := by
  intro i
  have h : (L1752Hi i).toQ - (L1752Cq i).toQ ≤ (L1752Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1752Ctx : NLCtx L1752Cert :=
  mkCtx L1752Cert L1752Hlo L1752Hhi L1752Hwlo L1752Hwhi

/-- **The packed terminal accepts `L1752`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1752Term : pCheckTerm L1752W L1752Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1752TermPos : ∀ x ∈ L1752Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1752Ctx) L1752W_le L1752W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1752Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1752Shape pshapes_len)
    L1752Shape hpos hfoldPS L1752Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1752Bank {x : Fin 6 → ℝ} (hx : x ∈ L1752Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1752TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1753 -/

def L1753Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1753Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1753Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1753Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1753Cert : NLICert6 := mkRad2Cert L1753Lo L1753Hi L1753Cq L1753Wq

def L1753W : Fin 6 → PInt := rad2W L1753Cert

theorem L1753W_le : ∀ i, (L1753Cert.wq i).toQ ≤ (L1753W i).toQ := rad2W_le _

theorem L1753W_nonneg : ∀ i, 0 ≤ (L1753Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1753Wq i).toQ := by fin_cases i <;> norm_num [L1753Wq, QR.toQ]
  exact h

theorem L1753Shape : L1753Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1753Hlo : ∀ i, ((L1753Lo i).toQ : ℝ) ≤ ((L1753Cq i).toQ : ℝ) := by
  intro i
  have h : (L1753Lo i).toQ ≤ (L1753Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1753Hhi : ∀ i, ((L1753Cq i).toQ : ℝ) ≤ ((L1753Hi i).toQ : ℝ) := by
  intro i
  have h : (L1753Cq i).toQ ≤ (L1753Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1753Hwlo : ∀ i, ((L1753Cq i).toQ : ℝ) - ((L1753Lo i).toQ : ℝ) ≤ ((L1753Wq i).toQ : ℝ) := by
  intro i
  have h : (L1753Cq i).toQ - (L1753Lo i).toQ ≤ (L1753Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1753Hwhi : ∀ i, ((L1753Hi i).toQ : ℝ) - ((L1753Cq i).toQ : ℝ) ≤ ((L1753Wq i).toQ : ℝ) := by
  intro i
  have h : (L1753Hi i).toQ - (L1753Cq i).toQ ≤ (L1753Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1753Ctx : NLCtx L1753Cert :=
  mkCtx L1753Cert L1753Hlo L1753Hhi L1753Hwlo L1753Hwhi

/-- **The packed terminal accepts `L1753`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1753Term : pCheckTerm L1753W L1753Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1753TermPos : ∀ x ∈ L1753Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1753Ctx) L1753W_le L1753W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1753Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1753Shape pshapes_len)
    L1753Shape hpos hfoldPS L1753Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1753Bank {x : Fin 6 → ℝ} (hx : x ∈ L1753Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1753TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1754 -/

def L1754Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1754Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1754Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1754Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1754Cert : NLICert6 := mkRad2Cert L1754Lo L1754Hi L1754Cq L1754Wq

def L1754W : Fin 6 → PInt := rad2W L1754Cert

theorem L1754W_le : ∀ i, (L1754Cert.wq i).toQ ≤ (L1754W i).toQ := rad2W_le _

theorem L1754W_nonneg : ∀ i, 0 ≤ (L1754Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1754Wq i).toQ := by fin_cases i <;> norm_num [L1754Wq, QR.toQ]
  exact h

theorem L1754Shape : L1754Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1754Hlo : ∀ i, ((L1754Lo i).toQ : ℝ) ≤ ((L1754Cq i).toQ : ℝ) := by
  intro i
  have h : (L1754Lo i).toQ ≤ (L1754Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1754Hhi : ∀ i, ((L1754Cq i).toQ : ℝ) ≤ ((L1754Hi i).toQ : ℝ) := by
  intro i
  have h : (L1754Cq i).toQ ≤ (L1754Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1754Hwlo : ∀ i, ((L1754Cq i).toQ : ℝ) - ((L1754Lo i).toQ : ℝ) ≤ ((L1754Wq i).toQ : ℝ) := by
  intro i
  have h : (L1754Cq i).toQ - (L1754Lo i).toQ ≤ (L1754Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1754Hwhi : ∀ i, ((L1754Hi i).toQ : ℝ) - ((L1754Cq i).toQ : ℝ) ≤ ((L1754Wq i).toQ : ℝ) := by
  intro i
  have h : (L1754Hi i).toQ - (L1754Cq i).toQ ≤ (L1754Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1754Ctx : NLCtx L1754Cert :=
  mkCtx L1754Cert L1754Hlo L1754Hhi L1754Hwlo L1754Hwhi

/-- **The packed terminal accepts `L1754`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1754Term : pCheckTerm L1754W L1754Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1754TermPos : ∀ x ∈ L1754Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1754Ctx) L1754W_le L1754W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1754Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1754Shape pshapes_len)
    L1754Shape hpos hfoldPS L1754Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1754Bank {x : Fin 6 → ℝ} (hx : x ∈ L1754Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1754TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1755 -/

def L1755Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1755Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1755Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1755Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1755Cert : NLICert6 := mkRad2Cert L1755Lo L1755Hi L1755Cq L1755Wq

def L1755W : Fin 6 → PInt := rad2W L1755Cert

theorem L1755W_le : ∀ i, (L1755Cert.wq i).toQ ≤ (L1755W i).toQ := rad2W_le _

theorem L1755W_nonneg : ∀ i, 0 ≤ (L1755Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1755Wq i).toQ := by fin_cases i <;> norm_num [L1755Wq, QR.toQ]
  exact h

theorem L1755Shape : L1755Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1755Hlo : ∀ i, ((L1755Lo i).toQ : ℝ) ≤ ((L1755Cq i).toQ : ℝ) := by
  intro i
  have h : (L1755Lo i).toQ ≤ (L1755Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1755Hhi : ∀ i, ((L1755Cq i).toQ : ℝ) ≤ ((L1755Hi i).toQ : ℝ) := by
  intro i
  have h : (L1755Cq i).toQ ≤ (L1755Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1755Hwlo : ∀ i, ((L1755Cq i).toQ : ℝ) - ((L1755Lo i).toQ : ℝ) ≤ ((L1755Wq i).toQ : ℝ) := by
  intro i
  have h : (L1755Cq i).toQ - (L1755Lo i).toQ ≤ (L1755Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1755Hwhi : ∀ i, ((L1755Hi i).toQ : ℝ) - ((L1755Cq i).toQ : ℝ) ≤ ((L1755Wq i).toQ : ℝ) := by
  intro i
  have h : (L1755Hi i).toQ - (L1755Cq i).toQ ≤ (L1755Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1755Ctx : NLCtx L1755Cert :=
  mkCtx L1755Cert L1755Hlo L1755Hhi L1755Hwlo L1755Hwhi

/-- **The packed terminal accepts `L1755`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1755Term : pCheckTerm L1755W L1755Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1755TermPos : ∀ x ∈ L1755Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1755Ctx) L1755W_le L1755W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1755Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1755Shape pshapes_len)
    L1755Shape hpos hfoldPS L1755Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1755Bank {x : Fin 6 → ℝ} (hx : x ∈ L1755Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1755TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1756 -/

def L1756Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1756Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1756Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1756Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1756Cert : NLICert6 := mkRad2Cert L1756Lo L1756Hi L1756Cq L1756Wq

def L1756W : Fin 6 → PInt := rad2W L1756Cert

theorem L1756W_le : ∀ i, (L1756Cert.wq i).toQ ≤ (L1756W i).toQ := rad2W_le _

theorem L1756W_nonneg : ∀ i, 0 ≤ (L1756Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1756Wq i).toQ := by fin_cases i <;> norm_num [L1756Wq, QR.toQ]
  exact h

theorem L1756Shape : L1756Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1756Hlo : ∀ i, ((L1756Lo i).toQ : ℝ) ≤ ((L1756Cq i).toQ : ℝ) := by
  intro i
  have h : (L1756Lo i).toQ ≤ (L1756Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1756Hhi : ∀ i, ((L1756Cq i).toQ : ℝ) ≤ ((L1756Hi i).toQ : ℝ) := by
  intro i
  have h : (L1756Cq i).toQ ≤ (L1756Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1756Hwlo : ∀ i, ((L1756Cq i).toQ : ℝ) - ((L1756Lo i).toQ : ℝ) ≤ ((L1756Wq i).toQ : ℝ) := by
  intro i
  have h : (L1756Cq i).toQ - (L1756Lo i).toQ ≤ (L1756Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1756Hwhi : ∀ i, ((L1756Hi i).toQ : ℝ) - ((L1756Cq i).toQ : ℝ) ≤ ((L1756Wq i).toQ : ℝ) := by
  intro i
  have h : (L1756Hi i).toQ - (L1756Cq i).toQ ≤ (L1756Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1756Ctx : NLCtx L1756Cert :=
  mkCtx L1756Cert L1756Hlo L1756Hhi L1756Hwlo L1756Hwhi

/-- **The packed terminal accepts `L1756`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1756Term : pCheckTerm L1756W L1756Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1756TermPos : ∀ x ∈ L1756Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1756Ctx) L1756W_le L1756W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1756Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1756Shape pshapes_len)
    L1756Shape hpos hfoldPS L1756Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1756Bank {x : Fin 6 → ℝ} (hx : x ∈ L1756Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1756TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1757 -/

def L1757Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1757Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1757Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1757Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1757Cert : NLICert6 := mkRad2Cert L1757Lo L1757Hi L1757Cq L1757Wq

def L1757W : Fin 6 → PInt := rad2W L1757Cert

theorem L1757W_le : ∀ i, (L1757Cert.wq i).toQ ≤ (L1757W i).toQ := rad2W_le _

theorem L1757W_nonneg : ∀ i, 0 ≤ (L1757Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1757Wq i).toQ := by fin_cases i <;> norm_num [L1757Wq, QR.toQ]
  exact h

theorem L1757Shape : L1757Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1757Hlo : ∀ i, ((L1757Lo i).toQ : ℝ) ≤ ((L1757Cq i).toQ : ℝ) := by
  intro i
  have h : (L1757Lo i).toQ ≤ (L1757Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1757Hhi : ∀ i, ((L1757Cq i).toQ : ℝ) ≤ ((L1757Hi i).toQ : ℝ) := by
  intro i
  have h : (L1757Cq i).toQ ≤ (L1757Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1757Hwlo : ∀ i, ((L1757Cq i).toQ : ℝ) - ((L1757Lo i).toQ : ℝ) ≤ ((L1757Wq i).toQ : ℝ) := by
  intro i
  have h : (L1757Cq i).toQ - (L1757Lo i).toQ ≤ (L1757Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1757Hwhi : ∀ i, ((L1757Hi i).toQ : ℝ) - ((L1757Cq i).toQ : ℝ) ≤ ((L1757Wq i).toQ : ℝ) := by
  intro i
  have h : (L1757Hi i).toQ - (L1757Cq i).toQ ≤ (L1757Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1757Ctx : NLCtx L1757Cert :=
  mkCtx L1757Cert L1757Hlo L1757Hhi L1757Hwlo L1757Hwhi

/-- **The packed terminal accepts `L1757`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1757Term : pCheckTerm L1757W L1757Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1757TermPos : ∀ x ∈ L1757Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1757Ctx) L1757W_le L1757W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1757Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1757Shape pshapes_len)
    L1757Shape hpos hfoldPS L1757Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1757Bank {x : Fin 6 → ℝ} (hx : x ∈ L1757Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1757TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1758 -/

def L1758Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1758Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1758Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1758Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1758Cert : NLICert6 := mkRad2Cert L1758Lo L1758Hi L1758Cq L1758Wq

def L1758W : Fin 6 → PInt := rad2W L1758Cert

theorem L1758W_le : ∀ i, (L1758Cert.wq i).toQ ≤ (L1758W i).toQ := rad2W_le _

theorem L1758W_nonneg : ∀ i, 0 ≤ (L1758Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1758Wq i).toQ := by fin_cases i <;> norm_num [L1758Wq, QR.toQ]
  exact h

theorem L1758Shape : L1758Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1758Hlo : ∀ i, ((L1758Lo i).toQ : ℝ) ≤ ((L1758Cq i).toQ : ℝ) := by
  intro i
  have h : (L1758Lo i).toQ ≤ (L1758Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1758Hhi : ∀ i, ((L1758Cq i).toQ : ℝ) ≤ ((L1758Hi i).toQ : ℝ) := by
  intro i
  have h : (L1758Cq i).toQ ≤ (L1758Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1758Hwlo : ∀ i, ((L1758Cq i).toQ : ℝ) - ((L1758Lo i).toQ : ℝ) ≤ ((L1758Wq i).toQ : ℝ) := by
  intro i
  have h : (L1758Cq i).toQ - (L1758Lo i).toQ ≤ (L1758Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1758Hwhi : ∀ i, ((L1758Hi i).toQ : ℝ) - ((L1758Cq i).toQ : ℝ) ≤ ((L1758Wq i).toQ : ℝ) := by
  intro i
  have h : (L1758Hi i).toQ - (L1758Cq i).toQ ≤ (L1758Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1758Ctx : NLCtx L1758Cert :=
  mkCtx L1758Cert L1758Hlo L1758Hhi L1758Hwlo L1758Hwhi

/-- **The packed terminal accepts `L1758`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1758Term : pCheckTerm L1758W L1758Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1758TermPos : ∀ x ∈ L1758Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1758Ctx) L1758W_le L1758W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1758Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1758Shape pshapes_len)
    L1758Shape hpos hfoldPS L1758Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1758Bank {x : Fin 6 → ℝ} (hx : x ∈ L1758Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1758TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1759 -/

def L1759Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1759Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1759Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1759Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1759Cert : NLICert6 := mkRad2Cert L1759Lo L1759Hi L1759Cq L1759Wq

def L1759W : Fin 6 → PInt := rad2W L1759Cert

theorem L1759W_le : ∀ i, (L1759Cert.wq i).toQ ≤ (L1759W i).toQ := rad2W_le _

theorem L1759W_nonneg : ∀ i, 0 ≤ (L1759Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1759Wq i).toQ := by fin_cases i <;> norm_num [L1759Wq, QR.toQ]
  exact h

theorem L1759Shape : L1759Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1759Hlo : ∀ i, ((L1759Lo i).toQ : ℝ) ≤ ((L1759Cq i).toQ : ℝ) := by
  intro i
  have h : (L1759Lo i).toQ ≤ (L1759Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1759Hhi : ∀ i, ((L1759Cq i).toQ : ℝ) ≤ ((L1759Hi i).toQ : ℝ) := by
  intro i
  have h : (L1759Cq i).toQ ≤ (L1759Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1759Hwlo : ∀ i, ((L1759Cq i).toQ : ℝ) - ((L1759Lo i).toQ : ℝ) ≤ ((L1759Wq i).toQ : ℝ) := by
  intro i
  have h : (L1759Cq i).toQ - (L1759Lo i).toQ ≤ (L1759Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1759Hwhi : ∀ i, ((L1759Hi i).toQ : ℝ) - ((L1759Cq i).toQ : ℝ) ≤ ((L1759Wq i).toQ : ℝ) := by
  intro i
  have h : (L1759Hi i).toQ - (L1759Cq i).toQ ≤ (L1759Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1759Ctx : NLCtx L1759Cert :=
  mkCtx L1759Cert L1759Hlo L1759Hhi L1759Hwlo L1759Hwhi

/-- **The packed terminal accepts `L1759`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1759Term : pCheckTerm L1759W L1759Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1759TermPos : ∀ x ∈ L1759Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1759Ctx) L1759W_le L1759W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1759Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1759Shape pshapes_len)
    L1759Shape hpos hfoldPS L1759Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1759Bank {x : Fin 6 → ℝ} (hx : x ∈ L1759Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1759TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
