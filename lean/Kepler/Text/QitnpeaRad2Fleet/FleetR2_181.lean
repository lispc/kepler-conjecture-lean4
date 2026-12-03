/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_181 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2896 -/

def L2896Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2896Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2896Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2896Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2896Cert : NLICert6 := mkRad2Cert L2896Lo L2896Hi L2896Cq L2896Wq

def L2896W : Fin 6 → PInt := rad2W L2896Cert

theorem L2896W_le : ∀ i, (L2896Cert.wq i).toQ ≤ (L2896W i).toQ := rad2W_le _

theorem L2896W_nonneg : ∀ i, 0 ≤ (L2896Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2896Wq i).toQ := by fin_cases i <;> norm_num [L2896Wq, QR.toQ]
  exact h

theorem L2896Shape : L2896Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2896Hlo : ∀ i, ((L2896Lo i).toQ : ℝ) ≤ ((L2896Cq i).toQ : ℝ) := by
  intro i
  have h : (L2896Lo i).toQ ≤ (L2896Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2896Hhi : ∀ i, ((L2896Cq i).toQ : ℝ) ≤ ((L2896Hi i).toQ : ℝ) := by
  intro i
  have h : (L2896Cq i).toQ ≤ (L2896Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2896Hwlo : ∀ i, ((L2896Cq i).toQ : ℝ) - ((L2896Lo i).toQ : ℝ) ≤ ((L2896Wq i).toQ : ℝ) := by
  intro i
  have h : (L2896Cq i).toQ - (L2896Lo i).toQ ≤ (L2896Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2896Hwhi : ∀ i, ((L2896Hi i).toQ : ℝ) - ((L2896Cq i).toQ : ℝ) ≤ ((L2896Wq i).toQ : ℝ) := by
  intro i
  have h : (L2896Hi i).toQ - (L2896Cq i).toQ ≤ (L2896Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2896Ctx : NLCtx L2896Cert :=
  mkCtx L2896Cert L2896Hlo L2896Hhi L2896Hwlo L2896Hwhi

/-- **The packed terminal accepts `L2896`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2896Term : pCheckTerm L2896W L2896Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2896TermPos : ∀ x ∈ L2896Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2896Ctx) L2896W_le L2896W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2896Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2896Shape pshapes_len)
    L2896Shape hpos hfoldPS L2896Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2896Bank {x : Fin 6 → ℝ} (hx : x ∈ L2896Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2896TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2897 -/

def L2897Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2897Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2897Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2897Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2897Cert : NLICert6 := mkRad2Cert L2897Lo L2897Hi L2897Cq L2897Wq

def L2897W : Fin 6 → PInt := rad2W L2897Cert

theorem L2897W_le : ∀ i, (L2897Cert.wq i).toQ ≤ (L2897W i).toQ := rad2W_le _

theorem L2897W_nonneg : ∀ i, 0 ≤ (L2897Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2897Wq i).toQ := by fin_cases i <;> norm_num [L2897Wq, QR.toQ]
  exact h

theorem L2897Shape : L2897Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2897Hlo : ∀ i, ((L2897Lo i).toQ : ℝ) ≤ ((L2897Cq i).toQ : ℝ) := by
  intro i
  have h : (L2897Lo i).toQ ≤ (L2897Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2897Hhi : ∀ i, ((L2897Cq i).toQ : ℝ) ≤ ((L2897Hi i).toQ : ℝ) := by
  intro i
  have h : (L2897Cq i).toQ ≤ (L2897Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2897Hwlo : ∀ i, ((L2897Cq i).toQ : ℝ) - ((L2897Lo i).toQ : ℝ) ≤ ((L2897Wq i).toQ : ℝ) := by
  intro i
  have h : (L2897Cq i).toQ - (L2897Lo i).toQ ≤ (L2897Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2897Hwhi : ∀ i, ((L2897Hi i).toQ : ℝ) - ((L2897Cq i).toQ : ℝ) ≤ ((L2897Wq i).toQ : ℝ) := by
  intro i
  have h : (L2897Hi i).toQ - (L2897Cq i).toQ ≤ (L2897Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2897Ctx : NLCtx L2897Cert :=
  mkCtx L2897Cert L2897Hlo L2897Hhi L2897Hwlo L2897Hwhi

/-- **The packed terminal accepts `L2897`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2897Term : pCheckTerm L2897W L2897Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2897TermPos : ∀ x ∈ L2897Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2897Ctx) L2897W_le L2897W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2897Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2897Shape pshapes_len)
    L2897Shape hpos hfoldPS L2897Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2897Bank {x : Fin 6 → ℝ} (hx : x ∈ L2897Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2897TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2898 -/

def L2898Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2898Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2898Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2898Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2898Cert : NLICert6 := mkRad2Cert L2898Lo L2898Hi L2898Cq L2898Wq

def L2898W : Fin 6 → PInt := rad2W L2898Cert

theorem L2898W_le : ∀ i, (L2898Cert.wq i).toQ ≤ (L2898W i).toQ := rad2W_le _

theorem L2898W_nonneg : ∀ i, 0 ≤ (L2898Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2898Wq i).toQ := by fin_cases i <;> norm_num [L2898Wq, QR.toQ]
  exact h

theorem L2898Shape : L2898Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2898Hlo : ∀ i, ((L2898Lo i).toQ : ℝ) ≤ ((L2898Cq i).toQ : ℝ) := by
  intro i
  have h : (L2898Lo i).toQ ≤ (L2898Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2898Hhi : ∀ i, ((L2898Cq i).toQ : ℝ) ≤ ((L2898Hi i).toQ : ℝ) := by
  intro i
  have h : (L2898Cq i).toQ ≤ (L2898Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2898Hwlo : ∀ i, ((L2898Cq i).toQ : ℝ) - ((L2898Lo i).toQ : ℝ) ≤ ((L2898Wq i).toQ : ℝ) := by
  intro i
  have h : (L2898Cq i).toQ - (L2898Lo i).toQ ≤ (L2898Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2898Hwhi : ∀ i, ((L2898Hi i).toQ : ℝ) - ((L2898Cq i).toQ : ℝ) ≤ ((L2898Wq i).toQ : ℝ) := by
  intro i
  have h : (L2898Hi i).toQ - (L2898Cq i).toQ ≤ (L2898Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2898Ctx : NLCtx L2898Cert :=
  mkCtx L2898Cert L2898Hlo L2898Hhi L2898Hwlo L2898Hwhi

/-- **The packed terminal accepts `L2898`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2898Term : pCheckTerm L2898W L2898Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2898TermPos : ∀ x ∈ L2898Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2898Ctx) L2898W_le L2898W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2898Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2898Shape pshapes_len)
    L2898Shape hpos hfoldPS L2898Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2898Bank {x : Fin 6 → ℝ} (hx : x ∈ L2898Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2898TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2899 -/

def L2899Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2899Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2899Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2899Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2899Cert : NLICert6 := mkRad2Cert L2899Lo L2899Hi L2899Cq L2899Wq

def L2899W : Fin 6 → PInt := rad2W L2899Cert

theorem L2899W_le : ∀ i, (L2899Cert.wq i).toQ ≤ (L2899W i).toQ := rad2W_le _

theorem L2899W_nonneg : ∀ i, 0 ≤ (L2899Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2899Wq i).toQ := by fin_cases i <;> norm_num [L2899Wq, QR.toQ]
  exact h

theorem L2899Shape : L2899Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2899Hlo : ∀ i, ((L2899Lo i).toQ : ℝ) ≤ ((L2899Cq i).toQ : ℝ) := by
  intro i
  have h : (L2899Lo i).toQ ≤ (L2899Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2899Hhi : ∀ i, ((L2899Cq i).toQ : ℝ) ≤ ((L2899Hi i).toQ : ℝ) := by
  intro i
  have h : (L2899Cq i).toQ ≤ (L2899Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2899Hwlo : ∀ i, ((L2899Cq i).toQ : ℝ) - ((L2899Lo i).toQ : ℝ) ≤ ((L2899Wq i).toQ : ℝ) := by
  intro i
  have h : (L2899Cq i).toQ - (L2899Lo i).toQ ≤ (L2899Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2899Hwhi : ∀ i, ((L2899Hi i).toQ : ℝ) - ((L2899Cq i).toQ : ℝ) ≤ ((L2899Wq i).toQ : ℝ) := by
  intro i
  have h : (L2899Hi i).toQ - (L2899Cq i).toQ ≤ (L2899Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2899Ctx : NLCtx L2899Cert :=
  mkCtx L2899Cert L2899Hlo L2899Hhi L2899Hwlo L2899Hwhi

/-- **The packed terminal accepts `L2899`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2899Term : pCheckTerm L2899W L2899Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2899TermPos : ∀ x ∈ L2899Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2899Ctx) L2899W_le L2899W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2899Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2899Shape pshapes_len)
    L2899Shape hpos hfoldPS L2899Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2899Bank {x : Fin 6 → ℝ} (hx : x ∈ L2899Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2899TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2900 -/

def L2900Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2900Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2900Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2900Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2900Cert : NLICert6 := mkRad2Cert L2900Lo L2900Hi L2900Cq L2900Wq

def L2900W : Fin 6 → PInt := rad2W L2900Cert

theorem L2900W_le : ∀ i, (L2900Cert.wq i).toQ ≤ (L2900W i).toQ := rad2W_le _

theorem L2900W_nonneg : ∀ i, 0 ≤ (L2900Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2900Wq i).toQ := by fin_cases i <;> norm_num [L2900Wq, QR.toQ]
  exact h

theorem L2900Shape : L2900Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2900Hlo : ∀ i, ((L2900Lo i).toQ : ℝ) ≤ ((L2900Cq i).toQ : ℝ) := by
  intro i
  have h : (L2900Lo i).toQ ≤ (L2900Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2900Hhi : ∀ i, ((L2900Cq i).toQ : ℝ) ≤ ((L2900Hi i).toQ : ℝ) := by
  intro i
  have h : (L2900Cq i).toQ ≤ (L2900Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2900Hwlo : ∀ i, ((L2900Cq i).toQ : ℝ) - ((L2900Lo i).toQ : ℝ) ≤ ((L2900Wq i).toQ : ℝ) := by
  intro i
  have h : (L2900Cq i).toQ - (L2900Lo i).toQ ≤ (L2900Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2900Hwhi : ∀ i, ((L2900Hi i).toQ : ℝ) - ((L2900Cq i).toQ : ℝ) ≤ ((L2900Wq i).toQ : ℝ) := by
  intro i
  have h : (L2900Hi i).toQ - (L2900Cq i).toQ ≤ (L2900Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2900Ctx : NLCtx L2900Cert :=
  mkCtx L2900Cert L2900Hlo L2900Hhi L2900Hwlo L2900Hwhi

/-- **The packed terminal accepts `L2900`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2900Term : pCheckTerm L2900W L2900Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2900TermPos : ∀ x ∈ L2900Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2900Ctx) L2900W_le L2900W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2900Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2900Shape pshapes_len)
    L2900Shape hpos hfoldPS L2900Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2900Bank {x : Fin 6 → ℝ} (hx : x ∈ L2900Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2900TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2901 -/

def L2901Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2901Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2901Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2901Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2901Cert : NLICert6 := mkRad2Cert L2901Lo L2901Hi L2901Cq L2901Wq

def L2901W : Fin 6 → PInt := rad2W L2901Cert

theorem L2901W_le : ∀ i, (L2901Cert.wq i).toQ ≤ (L2901W i).toQ := rad2W_le _

theorem L2901W_nonneg : ∀ i, 0 ≤ (L2901Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2901Wq i).toQ := by fin_cases i <;> norm_num [L2901Wq, QR.toQ]
  exact h

theorem L2901Shape : L2901Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2901Hlo : ∀ i, ((L2901Lo i).toQ : ℝ) ≤ ((L2901Cq i).toQ : ℝ) := by
  intro i
  have h : (L2901Lo i).toQ ≤ (L2901Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2901Hhi : ∀ i, ((L2901Cq i).toQ : ℝ) ≤ ((L2901Hi i).toQ : ℝ) := by
  intro i
  have h : (L2901Cq i).toQ ≤ (L2901Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2901Hwlo : ∀ i, ((L2901Cq i).toQ : ℝ) - ((L2901Lo i).toQ : ℝ) ≤ ((L2901Wq i).toQ : ℝ) := by
  intro i
  have h : (L2901Cq i).toQ - (L2901Lo i).toQ ≤ (L2901Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2901Hwhi : ∀ i, ((L2901Hi i).toQ : ℝ) - ((L2901Cq i).toQ : ℝ) ≤ ((L2901Wq i).toQ : ℝ) := by
  intro i
  have h : (L2901Hi i).toQ - (L2901Cq i).toQ ≤ (L2901Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2901Ctx : NLCtx L2901Cert :=
  mkCtx L2901Cert L2901Hlo L2901Hhi L2901Hwlo L2901Hwhi

/-- **The packed terminal accepts `L2901`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2901Term : pCheckTerm L2901W L2901Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2901TermPos : ∀ x ∈ L2901Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2901Ctx) L2901W_le L2901W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2901Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2901Shape pshapes_len)
    L2901Shape hpos hfoldPS L2901Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2901Bank {x : Fin 6 → ℝ} (hx : x ∈ L2901Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2901TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2902 -/

def L2902Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2902Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2902Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2902Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2902Cert : NLICert6 := mkRad2Cert L2902Lo L2902Hi L2902Cq L2902Wq

def L2902W : Fin 6 → PInt := rad2W L2902Cert

theorem L2902W_le : ∀ i, (L2902Cert.wq i).toQ ≤ (L2902W i).toQ := rad2W_le _

theorem L2902W_nonneg : ∀ i, 0 ≤ (L2902Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2902Wq i).toQ := by fin_cases i <;> norm_num [L2902Wq, QR.toQ]
  exact h

theorem L2902Shape : L2902Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2902Hlo : ∀ i, ((L2902Lo i).toQ : ℝ) ≤ ((L2902Cq i).toQ : ℝ) := by
  intro i
  have h : (L2902Lo i).toQ ≤ (L2902Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2902Hhi : ∀ i, ((L2902Cq i).toQ : ℝ) ≤ ((L2902Hi i).toQ : ℝ) := by
  intro i
  have h : (L2902Cq i).toQ ≤ (L2902Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2902Hwlo : ∀ i, ((L2902Cq i).toQ : ℝ) - ((L2902Lo i).toQ : ℝ) ≤ ((L2902Wq i).toQ : ℝ) := by
  intro i
  have h : (L2902Cq i).toQ - (L2902Lo i).toQ ≤ (L2902Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2902Hwhi : ∀ i, ((L2902Hi i).toQ : ℝ) - ((L2902Cq i).toQ : ℝ) ≤ ((L2902Wq i).toQ : ℝ) := by
  intro i
  have h : (L2902Hi i).toQ - (L2902Cq i).toQ ≤ (L2902Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2902Ctx : NLCtx L2902Cert :=
  mkCtx L2902Cert L2902Hlo L2902Hhi L2902Hwlo L2902Hwhi

/-- **The packed terminal accepts `L2902`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2902Term : pCheckTerm L2902W L2902Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2902TermPos : ∀ x ∈ L2902Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2902Ctx) L2902W_le L2902W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2902Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2902Shape pshapes_len)
    L2902Shape hpos hfoldPS L2902Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2902Bank {x : Fin 6 → ℝ} (hx : x ∈ L2902Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2902TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2903 -/

def L2903Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2903Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2903Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2903Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2903Cert : NLICert6 := mkRad2Cert L2903Lo L2903Hi L2903Cq L2903Wq

def L2903W : Fin 6 → PInt := rad2W L2903Cert

theorem L2903W_le : ∀ i, (L2903Cert.wq i).toQ ≤ (L2903W i).toQ := rad2W_le _

theorem L2903W_nonneg : ∀ i, 0 ≤ (L2903Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2903Wq i).toQ := by fin_cases i <;> norm_num [L2903Wq, QR.toQ]
  exact h

theorem L2903Shape : L2903Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2903Hlo : ∀ i, ((L2903Lo i).toQ : ℝ) ≤ ((L2903Cq i).toQ : ℝ) := by
  intro i
  have h : (L2903Lo i).toQ ≤ (L2903Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2903Hhi : ∀ i, ((L2903Cq i).toQ : ℝ) ≤ ((L2903Hi i).toQ : ℝ) := by
  intro i
  have h : (L2903Cq i).toQ ≤ (L2903Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2903Hwlo : ∀ i, ((L2903Cq i).toQ : ℝ) - ((L2903Lo i).toQ : ℝ) ≤ ((L2903Wq i).toQ : ℝ) := by
  intro i
  have h : (L2903Cq i).toQ - (L2903Lo i).toQ ≤ (L2903Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2903Hwhi : ∀ i, ((L2903Hi i).toQ : ℝ) - ((L2903Cq i).toQ : ℝ) ≤ ((L2903Wq i).toQ : ℝ) := by
  intro i
  have h : (L2903Hi i).toQ - (L2903Cq i).toQ ≤ (L2903Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2903Ctx : NLCtx L2903Cert :=
  mkCtx L2903Cert L2903Hlo L2903Hhi L2903Hwlo L2903Hwhi

/-- **The packed terminal accepts `L2903`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2903Term : pCheckTerm L2903W L2903Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2903TermPos : ∀ x ∈ L2903Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2903Ctx) L2903W_le L2903W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2903Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2903Shape pshapes_len)
    L2903Shape hpos hfoldPS L2903Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2903Bank {x : Fin 6 → ℝ} (hx : x ∈ L2903Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2903TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2904 -/

def L2904Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2904Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2904Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2904Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2904Cert : NLICert6 := mkRad2Cert L2904Lo L2904Hi L2904Cq L2904Wq

def L2904W : Fin 6 → PInt := rad2W L2904Cert

theorem L2904W_le : ∀ i, (L2904Cert.wq i).toQ ≤ (L2904W i).toQ := rad2W_le _

theorem L2904W_nonneg : ∀ i, 0 ≤ (L2904Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2904Wq i).toQ := by fin_cases i <;> norm_num [L2904Wq, QR.toQ]
  exact h

theorem L2904Shape : L2904Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2904Hlo : ∀ i, ((L2904Lo i).toQ : ℝ) ≤ ((L2904Cq i).toQ : ℝ) := by
  intro i
  have h : (L2904Lo i).toQ ≤ (L2904Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2904Hhi : ∀ i, ((L2904Cq i).toQ : ℝ) ≤ ((L2904Hi i).toQ : ℝ) := by
  intro i
  have h : (L2904Cq i).toQ ≤ (L2904Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2904Hwlo : ∀ i, ((L2904Cq i).toQ : ℝ) - ((L2904Lo i).toQ : ℝ) ≤ ((L2904Wq i).toQ : ℝ) := by
  intro i
  have h : (L2904Cq i).toQ - (L2904Lo i).toQ ≤ (L2904Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2904Hwhi : ∀ i, ((L2904Hi i).toQ : ℝ) - ((L2904Cq i).toQ : ℝ) ≤ ((L2904Wq i).toQ : ℝ) := by
  intro i
  have h : (L2904Hi i).toQ - (L2904Cq i).toQ ≤ (L2904Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2904Ctx : NLCtx L2904Cert :=
  mkCtx L2904Cert L2904Hlo L2904Hhi L2904Hwlo L2904Hwhi

/-- **The packed terminal accepts `L2904`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2904Term : pCheckTerm L2904W L2904Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2904TermPos : ∀ x ∈ L2904Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2904Ctx) L2904W_le L2904W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2904Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2904Shape pshapes_len)
    L2904Shape hpos hfoldPS L2904Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2904Bank {x : Fin 6 → ℝ} (hx : x ∈ L2904Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2904TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2905 -/

def L2905Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2905Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2905Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2905Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2905Cert : NLICert6 := mkRad2Cert L2905Lo L2905Hi L2905Cq L2905Wq

def L2905W : Fin 6 → PInt := rad2W L2905Cert

theorem L2905W_le : ∀ i, (L2905Cert.wq i).toQ ≤ (L2905W i).toQ := rad2W_le _

theorem L2905W_nonneg : ∀ i, 0 ≤ (L2905Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2905Wq i).toQ := by fin_cases i <;> norm_num [L2905Wq, QR.toQ]
  exact h

theorem L2905Shape : L2905Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2905Hlo : ∀ i, ((L2905Lo i).toQ : ℝ) ≤ ((L2905Cq i).toQ : ℝ) := by
  intro i
  have h : (L2905Lo i).toQ ≤ (L2905Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2905Hhi : ∀ i, ((L2905Cq i).toQ : ℝ) ≤ ((L2905Hi i).toQ : ℝ) := by
  intro i
  have h : (L2905Cq i).toQ ≤ (L2905Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2905Hwlo : ∀ i, ((L2905Cq i).toQ : ℝ) - ((L2905Lo i).toQ : ℝ) ≤ ((L2905Wq i).toQ : ℝ) := by
  intro i
  have h : (L2905Cq i).toQ - (L2905Lo i).toQ ≤ (L2905Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2905Hwhi : ∀ i, ((L2905Hi i).toQ : ℝ) - ((L2905Cq i).toQ : ℝ) ≤ ((L2905Wq i).toQ : ℝ) := by
  intro i
  have h : (L2905Hi i).toQ - (L2905Cq i).toQ ≤ (L2905Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2905Ctx : NLCtx L2905Cert :=
  mkCtx L2905Cert L2905Hlo L2905Hhi L2905Hwlo L2905Hwhi

/-- **The packed terminal accepts `L2905`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2905Term : pCheckTerm L2905W L2905Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2905TermPos : ∀ x ∈ L2905Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2905Ctx) L2905W_le L2905W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2905Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2905Shape pshapes_len)
    L2905Shape hpos hfoldPS L2905Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2905Bank {x : Fin 6 → ℝ} (hx : x ∈ L2905Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2905TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2906 -/

def L2906Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2906Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2906Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2906Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2906Cert : NLICert6 := mkRad2Cert L2906Lo L2906Hi L2906Cq L2906Wq

def L2906W : Fin 6 → PInt := rad2W L2906Cert

theorem L2906W_le : ∀ i, (L2906Cert.wq i).toQ ≤ (L2906W i).toQ := rad2W_le _

theorem L2906W_nonneg : ∀ i, 0 ≤ (L2906Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2906Wq i).toQ := by fin_cases i <;> norm_num [L2906Wq, QR.toQ]
  exact h

theorem L2906Shape : L2906Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2906Hlo : ∀ i, ((L2906Lo i).toQ : ℝ) ≤ ((L2906Cq i).toQ : ℝ) := by
  intro i
  have h : (L2906Lo i).toQ ≤ (L2906Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2906Hhi : ∀ i, ((L2906Cq i).toQ : ℝ) ≤ ((L2906Hi i).toQ : ℝ) := by
  intro i
  have h : (L2906Cq i).toQ ≤ (L2906Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2906Hwlo : ∀ i, ((L2906Cq i).toQ : ℝ) - ((L2906Lo i).toQ : ℝ) ≤ ((L2906Wq i).toQ : ℝ) := by
  intro i
  have h : (L2906Cq i).toQ - (L2906Lo i).toQ ≤ (L2906Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2906Hwhi : ∀ i, ((L2906Hi i).toQ : ℝ) - ((L2906Cq i).toQ : ℝ) ≤ ((L2906Wq i).toQ : ℝ) := by
  intro i
  have h : (L2906Hi i).toQ - (L2906Cq i).toQ ≤ (L2906Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2906Ctx : NLCtx L2906Cert :=
  mkCtx L2906Cert L2906Hlo L2906Hhi L2906Hwlo L2906Hwhi

/-- **The packed terminal accepts `L2906`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2906Term : pCheckTerm L2906W L2906Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2906TermPos : ∀ x ∈ L2906Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2906Ctx) L2906W_le L2906W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2906Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2906Shape pshapes_len)
    L2906Shape hpos hfoldPS L2906Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2906Bank {x : Fin 6 → ℝ} (hx : x ∈ L2906Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2906TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2907 -/

def L2907Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2907Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2907Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2907Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2907Cert : NLICert6 := mkRad2Cert L2907Lo L2907Hi L2907Cq L2907Wq

def L2907W : Fin 6 → PInt := rad2W L2907Cert

theorem L2907W_le : ∀ i, (L2907Cert.wq i).toQ ≤ (L2907W i).toQ := rad2W_le _

theorem L2907W_nonneg : ∀ i, 0 ≤ (L2907Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2907Wq i).toQ := by fin_cases i <;> norm_num [L2907Wq, QR.toQ]
  exact h

theorem L2907Shape : L2907Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2907Hlo : ∀ i, ((L2907Lo i).toQ : ℝ) ≤ ((L2907Cq i).toQ : ℝ) := by
  intro i
  have h : (L2907Lo i).toQ ≤ (L2907Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2907Hhi : ∀ i, ((L2907Cq i).toQ : ℝ) ≤ ((L2907Hi i).toQ : ℝ) := by
  intro i
  have h : (L2907Cq i).toQ ≤ (L2907Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2907Hwlo : ∀ i, ((L2907Cq i).toQ : ℝ) - ((L2907Lo i).toQ : ℝ) ≤ ((L2907Wq i).toQ : ℝ) := by
  intro i
  have h : (L2907Cq i).toQ - (L2907Lo i).toQ ≤ (L2907Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2907Hwhi : ∀ i, ((L2907Hi i).toQ : ℝ) - ((L2907Cq i).toQ : ℝ) ≤ ((L2907Wq i).toQ : ℝ) := by
  intro i
  have h : (L2907Hi i).toQ - (L2907Cq i).toQ ≤ (L2907Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2907Ctx : NLCtx L2907Cert :=
  mkCtx L2907Cert L2907Hlo L2907Hhi L2907Hwlo L2907Hwhi

/-- **The packed terminal accepts `L2907`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2907Term : pCheckTerm L2907W L2907Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2907TermPos : ∀ x ∈ L2907Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2907Ctx) L2907W_le L2907W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2907Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2907Shape pshapes_len)
    L2907Shape hpos hfoldPS L2907Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2907Bank {x : Fin 6 → ℝ} (hx : x ∈ L2907Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2907TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2908 -/

def L2908Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2908Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2908Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2908Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2908Cert : NLICert6 := mkRad2Cert L2908Lo L2908Hi L2908Cq L2908Wq

def L2908W : Fin 6 → PInt := rad2W L2908Cert

theorem L2908W_le : ∀ i, (L2908Cert.wq i).toQ ≤ (L2908W i).toQ := rad2W_le _

theorem L2908W_nonneg : ∀ i, 0 ≤ (L2908Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2908Wq i).toQ := by fin_cases i <;> norm_num [L2908Wq, QR.toQ]
  exact h

theorem L2908Shape : L2908Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2908Hlo : ∀ i, ((L2908Lo i).toQ : ℝ) ≤ ((L2908Cq i).toQ : ℝ) := by
  intro i
  have h : (L2908Lo i).toQ ≤ (L2908Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2908Hhi : ∀ i, ((L2908Cq i).toQ : ℝ) ≤ ((L2908Hi i).toQ : ℝ) := by
  intro i
  have h : (L2908Cq i).toQ ≤ (L2908Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2908Hwlo : ∀ i, ((L2908Cq i).toQ : ℝ) - ((L2908Lo i).toQ : ℝ) ≤ ((L2908Wq i).toQ : ℝ) := by
  intro i
  have h : (L2908Cq i).toQ - (L2908Lo i).toQ ≤ (L2908Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2908Hwhi : ∀ i, ((L2908Hi i).toQ : ℝ) - ((L2908Cq i).toQ : ℝ) ≤ ((L2908Wq i).toQ : ℝ) := by
  intro i
  have h : (L2908Hi i).toQ - (L2908Cq i).toQ ≤ (L2908Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2908Ctx : NLCtx L2908Cert :=
  mkCtx L2908Cert L2908Hlo L2908Hhi L2908Hwlo L2908Hwhi

/-- **The packed terminal accepts `L2908`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2908Term : pCheckTerm L2908W L2908Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2908TermPos : ∀ x ∈ L2908Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2908Ctx) L2908W_le L2908W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2908Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2908Shape pshapes_len)
    L2908Shape hpos hfoldPS L2908Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2908Bank {x : Fin 6 → ℝ} (hx : x ∈ L2908Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2908TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2909 -/

def L2909Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2909Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2909Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2909Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2909Cert : NLICert6 := mkRad2Cert L2909Lo L2909Hi L2909Cq L2909Wq

def L2909W : Fin 6 → PInt := rad2W L2909Cert

theorem L2909W_le : ∀ i, (L2909Cert.wq i).toQ ≤ (L2909W i).toQ := rad2W_le _

theorem L2909W_nonneg : ∀ i, 0 ≤ (L2909Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2909Wq i).toQ := by fin_cases i <;> norm_num [L2909Wq, QR.toQ]
  exact h

theorem L2909Shape : L2909Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2909Hlo : ∀ i, ((L2909Lo i).toQ : ℝ) ≤ ((L2909Cq i).toQ : ℝ) := by
  intro i
  have h : (L2909Lo i).toQ ≤ (L2909Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2909Hhi : ∀ i, ((L2909Cq i).toQ : ℝ) ≤ ((L2909Hi i).toQ : ℝ) := by
  intro i
  have h : (L2909Cq i).toQ ≤ (L2909Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2909Hwlo : ∀ i, ((L2909Cq i).toQ : ℝ) - ((L2909Lo i).toQ : ℝ) ≤ ((L2909Wq i).toQ : ℝ) := by
  intro i
  have h : (L2909Cq i).toQ - (L2909Lo i).toQ ≤ (L2909Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2909Hwhi : ∀ i, ((L2909Hi i).toQ : ℝ) - ((L2909Cq i).toQ : ℝ) ≤ ((L2909Wq i).toQ : ℝ) := by
  intro i
  have h : (L2909Hi i).toQ - (L2909Cq i).toQ ≤ (L2909Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2909Ctx : NLCtx L2909Cert :=
  mkCtx L2909Cert L2909Hlo L2909Hhi L2909Hwlo L2909Hwhi

/-- **The packed terminal accepts `L2909`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2909Term : pCheckTerm L2909W L2909Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2909TermPos : ∀ x ∈ L2909Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2909Ctx) L2909W_le L2909W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2909Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2909Shape pshapes_len)
    L2909Shape hpos hfoldPS L2909Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2909Bank {x : Fin 6 → ℝ} (hx : x ∈ L2909Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2909TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2910 -/

def L2910Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2910Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2910Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2910Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2910Cert : NLICert6 := mkRad2Cert L2910Lo L2910Hi L2910Cq L2910Wq

def L2910W : Fin 6 → PInt := rad2W L2910Cert

theorem L2910W_le : ∀ i, (L2910Cert.wq i).toQ ≤ (L2910W i).toQ := rad2W_le _

theorem L2910W_nonneg : ∀ i, 0 ≤ (L2910Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2910Wq i).toQ := by fin_cases i <;> norm_num [L2910Wq, QR.toQ]
  exact h

theorem L2910Shape : L2910Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2910Hlo : ∀ i, ((L2910Lo i).toQ : ℝ) ≤ ((L2910Cq i).toQ : ℝ) := by
  intro i
  have h : (L2910Lo i).toQ ≤ (L2910Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2910Hhi : ∀ i, ((L2910Cq i).toQ : ℝ) ≤ ((L2910Hi i).toQ : ℝ) := by
  intro i
  have h : (L2910Cq i).toQ ≤ (L2910Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2910Hwlo : ∀ i, ((L2910Cq i).toQ : ℝ) - ((L2910Lo i).toQ : ℝ) ≤ ((L2910Wq i).toQ : ℝ) := by
  intro i
  have h : (L2910Cq i).toQ - (L2910Lo i).toQ ≤ (L2910Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2910Hwhi : ∀ i, ((L2910Hi i).toQ : ℝ) - ((L2910Cq i).toQ : ℝ) ≤ ((L2910Wq i).toQ : ℝ) := by
  intro i
  have h : (L2910Hi i).toQ - (L2910Cq i).toQ ≤ (L2910Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2910Ctx : NLCtx L2910Cert :=
  mkCtx L2910Cert L2910Hlo L2910Hhi L2910Hwlo L2910Hwhi

/-- **The packed terminal accepts `L2910`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2910Term : pCheckTerm L2910W L2910Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2910TermPos : ∀ x ∈ L2910Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2910Ctx) L2910W_le L2910W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2910Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2910Shape pshapes_len)
    L2910Shape hpos hfoldPS L2910Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2910Bank {x : Fin 6 → ℝ} (hx : x ∈ L2910Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2910TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2911 -/

def L2911Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2911Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2911Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2911Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2911Cert : NLICert6 := mkRad2Cert L2911Lo L2911Hi L2911Cq L2911Wq

def L2911W : Fin 6 → PInt := rad2W L2911Cert

theorem L2911W_le : ∀ i, (L2911Cert.wq i).toQ ≤ (L2911W i).toQ := rad2W_le _

theorem L2911W_nonneg : ∀ i, 0 ≤ (L2911Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2911Wq i).toQ := by fin_cases i <;> norm_num [L2911Wq, QR.toQ]
  exact h

theorem L2911Shape : L2911Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2911Hlo : ∀ i, ((L2911Lo i).toQ : ℝ) ≤ ((L2911Cq i).toQ : ℝ) := by
  intro i
  have h : (L2911Lo i).toQ ≤ (L2911Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2911Hhi : ∀ i, ((L2911Cq i).toQ : ℝ) ≤ ((L2911Hi i).toQ : ℝ) := by
  intro i
  have h : (L2911Cq i).toQ ≤ (L2911Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2911Hwlo : ∀ i, ((L2911Cq i).toQ : ℝ) - ((L2911Lo i).toQ : ℝ) ≤ ((L2911Wq i).toQ : ℝ) := by
  intro i
  have h : (L2911Cq i).toQ - (L2911Lo i).toQ ≤ (L2911Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2911Hwhi : ∀ i, ((L2911Hi i).toQ : ℝ) - ((L2911Cq i).toQ : ℝ) ≤ ((L2911Wq i).toQ : ℝ) := by
  intro i
  have h : (L2911Hi i).toQ - (L2911Cq i).toQ ≤ (L2911Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2911Ctx : NLCtx L2911Cert :=
  mkCtx L2911Cert L2911Hlo L2911Hhi L2911Hwlo L2911Hwhi

/-- **The packed terminal accepts `L2911`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2911Term : pCheckTerm L2911W L2911Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2911TermPos : ∀ x ∈ L2911Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2911Ctx) L2911W_le L2911W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2911Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2911Shape pshapes_len)
    L2911Shape hpos hfoldPS L2911Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2911Bank {x : Fin 6 → ℝ} (hx : x ∈ L2911Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2911TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
