/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_056 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0896 -/

def L0896Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0896Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0896Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0896Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0896Cert : NLICert6 := mkRad2Cert L0896Lo L0896Hi L0896Cq L0896Wq

def L0896W : Fin 6 → PInt := rad2W L0896Cert

theorem L0896W_le : ∀ i, (L0896Cert.wq i).toQ ≤ (L0896W i).toQ := rad2W_le _

theorem L0896W_nonneg : ∀ i, 0 ≤ (L0896Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0896Wq i).toQ := by fin_cases i <;> norm_num [L0896Wq, QR.toQ]
  exact h

theorem L0896Shape : L0896Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0896Hlo : ∀ i, ((L0896Lo i).toQ : ℝ) ≤ ((L0896Cq i).toQ : ℝ) := by
  intro i
  have h : (L0896Lo i).toQ ≤ (L0896Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0896Hhi : ∀ i, ((L0896Cq i).toQ : ℝ) ≤ ((L0896Hi i).toQ : ℝ) := by
  intro i
  have h : (L0896Cq i).toQ ≤ (L0896Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0896Hwlo : ∀ i, ((L0896Cq i).toQ : ℝ) - ((L0896Lo i).toQ : ℝ) ≤ ((L0896Wq i).toQ : ℝ) := by
  intro i
  have h : (L0896Cq i).toQ - (L0896Lo i).toQ ≤ (L0896Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0896Hwhi : ∀ i, ((L0896Hi i).toQ : ℝ) - ((L0896Cq i).toQ : ℝ) ≤ ((L0896Wq i).toQ : ℝ) := by
  intro i
  have h : (L0896Hi i).toQ - (L0896Cq i).toQ ≤ (L0896Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0896Ctx : NLCtx L0896Cert :=
  mkCtx L0896Cert L0896Hlo L0896Hhi L0896Hwlo L0896Hwhi

/-- **The packed terminal accepts `L0896`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0896Term : pCheckTerm L0896W L0896Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0896TermPos : ∀ x ∈ L0896Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0896Ctx) L0896W_le L0896W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0896Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0896Shape pshapes_len)
    L0896Shape hpos hfoldPS L0896Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0896Bank {x : Fin 6 → ℝ} (hx : x ∈ L0896Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0896TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0897 -/

def L0897Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0897Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0897Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0897Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0897Cert : NLICert6 := mkRad2Cert L0897Lo L0897Hi L0897Cq L0897Wq

def L0897W : Fin 6 → PInt := rad2W L0897Cert

theorem L0897W_le : ∀ i, (L0897Cert.wq i).toQ ≤ (L0897W i).toQ := rad2W_le _

theorem L0897W_nonneg : ∀ i, 0 ≤ (L0897Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0897Wq i).toQ := by fin_cases i <;> norm_num [L0897Wq, QR.toQ]
  exact h

theorem L0897Shape : L0897Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0897Hlo : ∀ i, ((L0897Lo i).toQ : ℝ) ≤ ((L0897Cq i).toQ : ℝ) := by
  intro i
  have h : (L0897Lo i).toQ ≤ (L0897Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0897Hhi : ∀ i, ((L0897Cq i).toQ : ℝ) ≤ ((L0897Hi i).toQ : ℝ) := by
  intro i
  have h : (L0897Cq i).toQ ≤ (L0897Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0897Hwlo : ∀ i, ((L0897Cq i).toQ : ℝ) - ((L0897Lo i).toQ : ℝ) ≤ ((L0897Wq i).toQ : ℝ) := by
  intro i
  have h : (L0897Cq i).toQ - (L0897Lo i).toQ ≤ (L0897Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0897Hwhi : ∀ i, ((L0897Hi i).toQ : ℝ) - ((L0897Cq i).toQ : ℝ) ≤ ((L0897Wq i).toQ : ℝ) := by
  intro i
  have h : (L0897Hi i).toQ - (L0897Cq i).toQ ≤ (L0897Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0897Ctx : NLCtx L0897Cert :=
  mkCtx L0897Cert L0897Hlo L0897Hhi L0897Hwlo L0897Hwhi

/-- **The packed terminal accepts `L0897`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0897Term : pCheckTerm L0897W L0897Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0897TermPos : ∀ x ∈ L0897Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0897Ctx) L0897W_le L0897W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0897Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0897Shape pshapes_len)
    L0897Shape hpos hfoldPS L0897Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0897Bank {x : Fin 6 → ℝ} (hx : x ∈ L0897Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0897TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0898 -/

def L0898Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0898Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0898Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0898Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0898Cert : NLICert6 := mkRad2Cert L0898Lo L0898Hi L0898Cq L0898Wq

def L0898W : Fin 6 → PInt := rad2W L0898Cert

theorem L0898W_le : ∀ i, (L0898Cert.wq i).toQ ≤ (L0898W i).toQ := rad2W_le _

theorem L0898W_nonneg : ∀ i, 0 ≤ (L0898Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0898Wq i).toQ := by fin_cases i <;> norm_num [L0898Wq, QR.toQ]
  exact h

theorem L0898Shape : L0898Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0898Hlo : ∀ i, ((L0898Lo i).toQ : ℝ) ≤ ((L0898Cq i).toQ : ℝ) := by
  intro i
  have h : (L0898Lo i).toQ ≤ (L0898Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0898Hhi : ∀ i, ((L0898Cq i).toQ : ℝ) ≤ ((L0898Hi i).toQ : ℝ) := by
  intro i
  have h : (L0898Cq i).toQ ≤ (L0898Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0898Hwlo : ∀ i, ((L0898Cq i).toQ : ℝ) - ((L0898Lo i).toQ : ℝ) ≤ ((L0898Wq i).toQ : ℝ) := by
  intro i
  have h : (L0898Cq i).toQ - (L0898Lo i).toQ ≤ (L0898Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0898Hwhi : ∀ i, ((L0898Hi i).toQ : ℝ) - ((L0898Cq i).toQ : ℝ) ≤ ((L0898Wq i).toQ : ℝ) := by
  intro i
  have h : (L0898Hi i).toQ - (L0898Cq i).toQ ≤ (L0898Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0898Ctx : NLCtx L0898Cert :=
  mkCtx L0898Cert L0898Hlo L0898Hhi L0898Hwlo L0898Hwhi

/-- **The packed terminal accepts `L0898`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0898Term : pCheckTerm L0898W L0898Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0898TermPos : ∀ x ∈ L0898Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0898Ctx) L0898W_le L0898W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0898Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0898Shape pshapes_len)
    L0898Shape hpos hfoldPS L0898Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0898Bank {x : Fin 6 → ℝ} (hx : x ∈ L0898Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0898TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0899 -/

def L0899Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0899Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0899Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0899Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0899Cert : NLICert6 := mkRad2Cert L0899Lo L0899Hi L0899Cq L0899Wq

def L0899W : Fin 6 → PInt := rad2W L0899Cert

theorem L0899W_le : ∀ i, (L0899Cert.wq i).toQ ≤ (L0899W i).toQ := rad2W_le _

theorem L0899W_nonneg : ∀ i, 0 ≤ (L0899Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0899Wq i).toQ := by fin_cases i <;> norm_num [L0899Wq, QR.toQ]
  exact h

theorem L0899Shape : L0899Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0899Hlo : ∀ i, ((L0899Lo i).toQ : ℝ) ≤ ((L0899Cq i).toQ : ℝ) := by
  intro i
  have h : (L0899Lo i).toQ ≤ (L0899Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0899Hhi : ∀ i, ((L0899Cq i).toQ : ℝ) ≤ ((L0899Hi i).toQ : ℝ) := by
  intro i
  have h : (L0899Cq i).toQ ≤ (L0899Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0899Hwlo : ∀ i, ((L0899Cq i).toQ : ℝ) - ((L0899Lo i).toQ : ℝ) ≤ ((L0899Wq i).toQ : ℝ) := by
  intro i
  have h : (L0899Cq i).toQ - (L0899Lo i).toQ ≤ (L0899Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0899Hwhi : ∀ i, ((L0899Hi i).toQ : ℝ) - ((L0899Cq i).toQ : ℝ) ≤ ((L0899Wq i).toQ : ℝ) := by
  intro i
  have h : (L0899Hi i).toQ - (L0899Cq i).toQ ≤ (L0899Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0899Ctx : NLCtx L0899Cert :=
  mkCtx L0899Cert L0899Hlo L0899Hhi L0899Hwlo L0899Hwhi

/-- **The packed terminal accepts `L0899`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0899Term : pCheckTerm L0899W L0899Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0899TermPos : ∀ x ∈ L0899Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0899Ctx) L0899W_le L0899W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0899Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0899Shape pshapes_len)
    L0899Shape hpos hfoldPS L0899Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0899Bank {x : Fin 6 → ℝ} (hx : x ∈ L0899Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0899TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0900 -/

def L0900Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0900Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0900Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0900Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0900Cert : NLICert6 := mkRad2Cert L0900Lo L0900Hi L0900Cq L0900Wq

def L0900W : Fin 6 → PInt := rad2W L0900Cert

theorem L0900W_le : ∀ i, (L0900Cert.wq i).toQ ≤ (L0900W i).toQ := rad2W_le _

theorem L0900W_nonneg : ∀ i, 0 ≤ (L0900Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0900Wq i).toQ := by fin_cases i <;> norm_num [L0900Wq, QR.toQ]
  exact h

theorem L0900Shape : L0900Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0900Hlo : ∀ i, ((L0900Lo i).toQ : ℝ) ≤ ((L0900Cq i).toQ : ℝ) := by
  intro i
  have h : (L0900Lo i).toQ ≤ (L0900Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0900Hhi : ∀ i, ((L0900Cq i).toQ : ℝ) ≤ ((L0900Hi i).toQ : ℝ) := by
  intro i
  have h : (L0900Cq i).toQ ≤ (L0900Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0900Hwlo : ∀ i, ((L0900Cq i).toQ : ℝ) - ((L0900Lo i).toQ : ℝ) ≤ ((L0900Wq i).toQ : ℝ) := by
  intro i
  have h : (L0900Cq i).toQ - (L0900Lo i).toQ ≤ (L0900Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0900Hwhi : ∀ i, ((L0900Hi i).toQ : ℝ) - ((L0900Cq i).toQ : ℝ) ≤ ((L0900Wq i).toQ : ℝ) := by
  intro i
  have h : (L0900Hi i).toQ - (L0900Cq i).toQ ≤ (L0900Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0900Ctx : NLCtx L0900Cert :=
  mkCtx L0900Cert L0900Hlo L0900Hhi L0900Hwlo L0900Hwhi

/-- **The packed terminal accepts `L0900`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0900Term : pCheckTerm L0900W L0900Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0900TermPos : ∀ x ∈ L0900Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0900Ctx) L0900W_le L0900W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0900Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0900Shape pshapes_len)
    L0900Shape hpos hfoldPS L0900Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0900Bank {x : Fin 6 → ℝ} (hx : x ∈ L0900Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0900TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0901 -/

def L0901Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0901Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0901Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0901Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0901Cert : NLICert6 := mkRad2Cert L0901Lo L0901Hi L0901Cq L0901Wq

def L0901W : Fin 6 → PInt := rad2W L0901Cert

theorem L0901W_le : ∀ i, (L0901Cert.wq i).toQ ≤ (L0901W i).toQ := rad2W_le _

theorem L0901W_nonneg : ∀ i, 0 ≤ (L0901Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0901Wq i).toQ := by fin_cases i <;> norm_num [L0901Wq, QR.toQ]
  exact h

theorem L0901Shape : L0901Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0901Hlo : ∀ i, ((L0901Lo i).toQ : ℝ) ≤ ((L0901Cq i).toQ : ℝ) := by
  intro i
  have h : (L0901Lo i).toQ ≤ (L0901Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0901Hhi : ∀ i, ((L0901Cq i).toQ : ℝ) ≤ ((L0901Hi i).toQ : ℝ) := by
  intro i
  have h : (L0901Cq i).toQ ≤ (L0901Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0901Hwlo : ∀ i, ((L0901Cq i).toQ : ℝ) - ((L0901Lo i).toQ : ℝ) ≤ ((L0901Wq i).toQ : ℝ) := by
  intro i
  have h : (L0901Cq i).toQ - (L0901Lo i).toQ ≤ (L0901Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0901Hwhi : ∀ i, ((L0901Hi i).toQ : ℝ) - ((L0901Cq i).toQ : ℝ) ≤ ((L0901Wq i).toQ : ℝ) := by
  intro i
  have h : (L0901Hi i).toQ - (L0901Cq i).toQ ≤ (L0901Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0901Ctx : NLCtx L0901Cert :=
  mkCtx L0901Cert L0901Hlo L0901Hhi L0901Hwlo L0901Hwhi

/-- **The packed terminal accepts `L0901`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0901Term : pCheckTerm L0901W L0901Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0901TermPos : ∀ x ∈ L0901Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0901Ctx) L0901W_le L0901W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0901Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0901Shape pshapes_len)
    L0901Shape hpos hfoldPS L0901Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0901Bank {x : Fin 6 → ℝ} (hx : x ∈ L0901Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0901TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0902 -/

def L0902Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0902Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0902Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0902Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0902Cert : NLICert6 := mkRad2Cert L0902Lo L0902Hi L0902Cq L0902Wq

def L0902W : Fin 6 → PInt := rad2W L0902Cert

theorem L0902W_le : ∀ i, (L0902Cert.wq i).toQ ≤ (L0902W i).toQ := rad2W_le _

theorem L0902W_nonneg : ∀ i, 0 ≤ (L0902Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0902Wq i).toQ := by fin_cases i <;> norm_num [L0902Wq, QR.toQ]
  exact h

theorem L0902Shape : L0902Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0902Hlo : ∀ i, ((L0902Lo i).toQ : ℝ) ≤ ((L0902Cq i).toQ : ℝ) := by
  intro i
  have h : (L0902Lo i).toQ ≤ (L0902Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0902Hhi : ∀ i, ((L0902Cq i).toQ : ℝ) ≤ ((L0902Hi i).toQ : ℝ) := by
  intro i
  have h : (L0902Cq i).toQ ≤ (L0902Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0902Hwlo : ∀ i, ((L0902Cq i).toQ : ℝ) - ((L0902Lo i).toQ : ℝ) ≤ ((L0902Wq i).toQ : ℝ) := by
  intro i
  have h : (L0902Cq i).toQ - (L0902Lo i).toQ ≤ (L0902Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0902Hwhi : ∀ i, ((L0902Hi i).toQ : ℝ) - ((L0902Cq i).toQ : ℝ) ≤ ((L0902Wq i).toQ : ℝ) := by
  intro i
  have h : (L0902Hi i).toQ - (L0902Cq i).toQ ≤ (L0902Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0902Ctx : NLCtx L0902Cert :=
  mkCtx L0902Cert L0902Hlo L0902Hhi L0902Hwlo L0902Hwhi

/-- **The packed terminal accepts `L0902`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0902Term : pCheckTerm L0902W L0902Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0902TermPos : ∀ x ∈ L0902Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0902Ctx) L0902W_le L0902W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0902Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0902Shape pshapes_len)
    L0902Shape hpos hfoldPS L0902Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0902Bank {x : Fin 6 → ℝ} (hx : x ∈ L0902Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0902TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0903 -/

def L0903Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0903Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0903Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0903Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0903Cert : NLICert6 := mkRad2Cert L0903Lo L0903Hi L0903Cq L0903Wq

def L0903W : Fin 6 → PInt := rad2W L0903Cert

theorem L0903W_le : ∀ i, (L0903Cert.wq i).toQ ≤ (L0903W i).toQ := rad2W_le _

theorem L0903W_nonneg : ∀ i, 0 ≤ (L0903Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0903Wq i).toQ := by fin_cases i <;> norm_num [L0903Wq, QR.toQ]
  exact h

theorem L0903Shape : L0903Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0903Hlo : ∀ i, ((L0903Lo i).toQ : ℝ) ≤ ((L0903Cq i).toQ : ℝ) := by
  intro i
  have h : (L0903Lo i).toQ ≤ (L0903Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0903Hhi : ∀ i, ((L0903Cq i).toQ : ℝ) ≤ ((L0903Hi i).toQ : ℝ) := by
  intro i
  have h : (L0903Cq i).toQ ≤ (L0903Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0903Hwlo : ∀ i, ((L0903Cq i).toQ : ℝ) - ((L0903Lo i).toQ : ℝ) ≤ ((L0903Wq i).toQ : ℝ) := by
  intro i
  have h : (L0903Cq i).toQ - (L0903Lo i).toQ ≤ (L0903Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0903Hwhi : ∀ i, ((L0903Hi i).toQ : ℝ) - ((L0903Cq i).toQ : ℝ) ≤ ((L0903Wq i).toQ : ℝ) := by
  intro i
  have h : (L0903Hi i).toQ - (L0903Cq i).toQ ≤ (L0903Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0903Ctx : NLCtx L0903Cert :=
  mkCtx L0903Cert L0903Hlo L0903Hhi L0903Hwlo L0903Hwhi

/-- **The packed terminal accepts `L0903`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0903Term : pCheckTerm L0903W L0903Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0903TermPos : ∀ x ∈ L0903Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0903Ctx) L0903W_le L0903W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0903Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0903Shape pshapes_len)
    L0903Shape hpos hfoldPS L0903Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0903Bank {x : Fin 6 → ℝ} (hx : x ∈ L0903Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0903TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0904 -/

def L0904Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0904Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0904Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0904Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0904Cert : NLICert6 := mkRad2Cert L0904Lo L0904Hi L0904Cq L0904Wq

def L0904W : Fin 6 → PInt := rad2W L0904Cert

theorem L0904W_le : ∀ i, (L0904Cert.wq i).toQ ≤ (L0904W i).toQ := rad2W_le _

theorem L0904W_nonneg : ∀ i, 0 ≤ (L0904Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0904Wq i).toQ := by fin_cases i <;> norm_num [L0904Wq, QR.toQ]
  exact h

theorem L0904Shape : L0904Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0904Hlo : ∀ i, ((L0904Lo i).toQ : ℝ) ≤ ((L0904Cq i).toQ : ℝ) := by
  intro i
  have h : (L0904Lo i).toQ ≤ (L0904Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0904Hhi : ∀ i, ((L0904Cq i).toQ : ℝ) ≤ ((L0904Hi i).toQ : ℝ) := by
  intro i
  have h : (L0904Cq i).toQ ≤ (L0904Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0904Hwlo : ∀ i, ((L0904Cq i).toQ : ℝ) - ((L0904Lo i).toQ : ℝ) ≤ ((L0904Wq i).toQ : ℝ) := by
  intro i
  have h : (L0904Cq i).toQ - (L0904Lo i).toQ ≤ (L0904Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0904Hwhi : ∀ i, ((L0904Hi i).toQ : ℝ) - ((L0904Cq i).toQ : ℝ) ≤ ((L0904Wq i).toQ : ℝ) := by
  intro i
  have h : (L0904Hi i).toQ - (L0904Cq i).toQ ≤ (L0904Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0904Ctx : NLCtx L0904Cert :=
  mkCtx L0904Cert L0904Hlo L0904Hhi L0904Hwlo L0904Hwhi

/-- **The packed terminal accepts `L0904`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0904Term : pCheckTerm L0904W L0904Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0904TermPos : ∀ x ∈ L0904Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0904Ctx) L0904W_le L0904W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0904Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0904Shape pshapes_len)
    L0904Shape hpos hfoldPS L0904Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0904Bank {x : Fin 6 → ℝ} (hx : x ∈ L0904Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0904TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0905 -/

def L0905Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0905Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0905Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0905Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0905Cert : NLICert6 := mkRad2Cert L0905Lo L0905Hi L0905Cq L0905Wq

def L0905W : Fin 6 → PInt := rad2W L0905Cert

theorem L0905W_le : ∀ i, (L0905Cert.wq i).toQ ≤ (L0905W i).toQ := rad2W_le _

theorem L0905W_nonneg : ∀ i, 0 ≤ (L0905Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0905Wq i).toQ := by fin_cases i <;> norm_num [L0905Wq, QR.toQ]
  exact h

theorem L0905Shape : L0905Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0905Hlo : ∀ i, ((L0905Lo i).toQ : ℝ) ≤ ((L0905Cq i).toQ : ℝ) := by
  intro i
  have h : (L0905Lo i).toQ ≤ (L0905Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0905Hhi : ∀ i, ((L0905Cq i).toQ : ℝ) ≤ ((L0905Hi i).toQ : ℝ) := by
  intro i
  have h : (L0905Cq i).toQ ≤ (L0905Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0905Hwlo : ∀ i, ((L0905Cq i).toQ : ℝ) - ((L0905Lo i).toQ : ℝ) ≤ ((L0905Wq i).toQ : ℝ) := by
  intro i
  have h : (L0905Cq i).toQ - (L0905Lo i).toQ ≤ (L0905Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0905Hwhi : ∀ i, ((L0905Hi i).toQ : ℝ) - ((L0905Cq i).toQ : ℝ) ≤ ((L0905Wq i).toQ : ℝ) := by
  intro i
  have h : (L0905Hi i).toQ - (L0905Cq i).toQ ≤ (L0905Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0905Ctx : NLCtx L0905Cert :=
  mkCtx L0905Cert L0905Hlo L0905Hhi L0905Hwlo L0905Hwhi

/-- **The packed terminal accepts `L0905`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0905Term : pCheckTerm L0905W L0905Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0905TermPos : ∀ x ∈ L0905Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0905Ctx) L0905W_le L0905W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0905Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0905Shape pshapes_len)
    L0905Shape hpos hfoldPS L0905Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0905Bank {x : Fin 6 → ℝ} (hx : x ∈ L0905Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0905TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0906 -/

def L0906Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0906Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0906Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(210191 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0906Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0906Cert : NLICert6 := mkRad2Cert L0906Lo L0906Hi L0906Cq L0906Wq

def L0906W : Fin 6 → PInt := rad2W L0906Cert

theorem L0906W_le : ∀ i, (L0906Cert.wq i).toQ ≤ (L0906W i).toQ := rad2W_le _

theorem L0906W_nonneg : ∀ i, 0 ≤ (L0906Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0906Wq i).toQ := by fin_cases i <;> norm_num [L0906Wq, QR.toQ]
  exact h

theorem L0906Shape : L0906Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0906Hlo : ∀ i, ((L0906Lo i).toQ : ℝ) ≤ ((L0906Cq i).toQ : ℝ) := by
  intro i
  have h : (L0906Lo i).toQ ≤ (L0906Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0906Hhi : ∀ i, ((L0906Cq i).toQ : ℝ) ≤ ((L0906Hi i).toQ : ℝ) := by
  intro i
  have h : (L0906Cq i).toQ ≤ (L0906Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0906Hwlo : ∀ i, ((L0906Cq i).toQ : ℝ) - ((L0906Lo i).toQ : ℝ) ≤ ((L0906Wq i).toQ : ℝ) := by
  intro i
  have h : (L0906Cq i).toQ - (L0906Lo i).toQ ≤ (L0906Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0906Hwhi : ∀ i, ((L0906Hi i).toQ : ℝ) - ((L0906Cq i).toQ : ℝ) ≤ ((L0906Wq i).toQ : ℝ) := by
  intro i
  have h : (L0906Hi i).toQ - (L0906Cq i).toQ ≤ (L0906Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0906Ctx : NLCtx L0906Cert :=
  mkCtx L0906Cert L0906Hlo L0906Hhi L0906Hwlo L0906Hwhi

/-- **The packed terminal accepts `L0906`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0906Term : pCheckTerm L0906W L0906Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0906TermPos : ∀ x ∈ L0906Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0906Ctx) L0906W_le L0906W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0906Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0906Shape pshapes_len)
    L0906Shape hpos hfoldPS L0906Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0906Bank {x : Fin 6 → ℝ} (hx : x ∈ L0906Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0906TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0907 -/

def L0907Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0907Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0907Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(210191 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0907Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0907Cert : NLICert6 := mkRad2Cert L0907Lo L0907Hi L0907Cq L0907Wq

def L0907W : Fin 6 → PInt := rad2W L0907Cert

theorem L0907W_le : ∀ i, (L0907Cert.wq i).toQ ≤ (L0907W i).toQ := rad2W_le _

theorem L0907W_nonneg : ∀ i, 0 ≤ (L0907Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0907Wq i).toQ := by fin_cases i <;> norm_num [L0907Wq, QR.toQ]
  exact h

theorem L0907Shape : L0907Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0907Hlo : ∀ i, ((L0907Lo i).toQ : ℝ) ≤ ((L0907Cq i).toQ : ℝ) := by
  intro i
  have h : (L0907Lo i).toQ ≤ (L0907Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0907Hhi : ∀ i, ((L0907Cq i).toQ : ℝ) ≤ ((L0907Hi i).toQ : ℝ) := by
  intro i
  have h : (L0907Cq i).toQ ≤ (L0907Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0907Hwlo : ∀ i, ((L0907Cq i).toQ : ℝ) - ((L0907Lo i).toQ : ℝ) ≤ ((L0907Wq i).toQ : ℝ) := by
  intro i
  have h : (L0907Cq i).toQ - (L0907Lo i).toQ ≤ (L0907Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0907Hwhi : ∀ i, ((L0907Hi i).toQ : ℝ) - ((L0907Cq i).toQ : ℝ) ≤ ((L0907Wq i).toQ : ℝ) := by
  intro i
  have h : (L0907Hi i).toQ - (L0907Cq i).toQ ≤ (L0907Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0907Ctx : NLCtx L0907Cert :=
  mkCtx L0907Cert L0907Hlo L0907Hhi L0907Hwlo L0907Hwhi

/-- **The packed terminal accepts `L0907`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0907Term : pCheckTerm L0907W L0907Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0907TermPos : ∀ x ∈ L0907Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0907Ctx) L0907W_le L0907W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0907Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0907Shape pshapes_len)
    L0907Shape hpos hfoldPS L0907Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0907Bank {x : Fin 6 → ℝ} (hx : x ∈ L0907Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0907TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0908 -/

def L0908Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0908Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0908Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0908Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0908Cert : NLICert6 := mkRad2Cert L0908Lo L0908Hi L0908Cq L0908Wq

def L0908W : Fin 6 → PInt := rad2W L0908Cert

theorem L0908W_le : ∀ i, (L0908Cert.wq i).toQ ≤ (L0908W i).toQ := rad2W_le _

theorem L0908W_nonneg : ∀ i, 0 ≤ (L0908Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0908Wq i).toQ := by fin_cases i <;> norm_num [L0908Wq, QR.toQ]
  exact h

theorem L0908Shape : L0908Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0908Hlo : ∀ i, ((L0908Lo i).toQ : ℝ) ≤ ((L0908Cq i).toQ : ℝ) := by
  intro i
  have h : (L0908Lo i).toQ ≤ (L0908Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0908Hhi : ∀ i, ((L0908Cq i).toQ : ℝ) ≤ ((L0908Hi i).toQ : ℝ) := by
  intro i
  have h : (L0908Cq i).toQ ≤ (L0908Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0908Hwlo : ∀ i, ((L0908Cq i).toQ : ℝ) - ((L0908Lo i).toQ : ℝ) ≤ ((L0908Wq i).toQ : ℝ) := by
  intro i
  have h : (L0908Cq i).toQ - (L0908Lo i).toQ ≤ (L0908Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0908Hwhi : ∀ i, ((L0908Hi i).toQ : ℝ) - ((L0908Cq i).toQ : ℝ) ≤ ((L0908Wq i).toQ : ℝ) := by
  intro i
  have h : (L0908Hi i).toQ - (L0908Cq i).toQ ≤ (L0908Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0908Ctx : NLCtx L0908Cert :=
  mkCtx L0908Cert L0908Hlo L0908Hhi L0908Hwlo L0908Hwhi

/-- **The packed terminal accepts `L0908`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0908Term : pCheckTerm L0908W L0908Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0908TermPos : ∀ x ∈ L0908Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0908Ctx) L0908W_le L0908W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0908Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0908Shape pshapes_len)
    L0908Shape hpos hfoldPS L0908Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0908Bank {x : Fin 6 → ℝ} (hx : x ∈ L0908Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0908TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0909 -/

def L0909Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0909Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0909Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0909Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0909Cert : NLICert6 := mkRad2Cert L0909Lo L0909Hi L0909Cq L0909Wq

def L0909W : Fin 6 → PInt := rad2W L0909Cert

theorem L0909W_le : ∀ i, (L0909Cert.wq i).toQ ≤ (L0909W i).toQ := rad2W_le _

theorem L0909W_nonneg : ∀ i, 0 ≤ (L0909Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0909Wq i).toQ := by fin_cases i <;> norm_num [L0909Wq, QR.toQ]
  exact h

theorem L0909Shape : L0909Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0909Hlo : ∀ i, ((L0909Lo i).toQ : ℝ) ≤ ((L0909Cq i).toQ : ℝ) := by
  intro i
  have h : (L0909Lo i).toQ ≤ (L0909Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0909Hhi : ∀ i, ((L0909Cq i).toQ : ℝ) ≤ ((L0909Hi i).toQ : ℝ) := by
  intro i
  have h : (L0909Cq i).toQ ≤ (L0909Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0909Hwlo : ∀ i, ((L0909Cq i).toQ : ℝ) - ((L0909Lo i).toQ : ℝ) ≤ ((L0909Wq i).toQ : ℝ) := by
  intro i
  have h : (L0909Cq i).toQ - (L0909Lo i).toQ ≤ (L0909Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0909Hwhi : ∀ i, ((L0909Hi i).toQ : ℝ) - ((L0909Cq i).toQ : ℝ) ≤ ((L0909Wq i).toQ : ℝ) := by
  intro i
  have h : (L0909Hi i).toQ - (L0909Cq i).toQ ≤ (L0909Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0909Ctx : NLCtx L0909Cert :=
  mkCtx L0909Cert L0909Hlo L0909Hhi L0909Hwlo L0909Hwhi

/-- **The packed terminal accepts `L0909`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0909Term : pCheckTerm L0909W L0909Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0909TermPos : ∀ x ∈ L0909Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0909Ctx) L0909W_le L0909W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0909Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0909Shape pshapes_len)
    L0909Shape hpos hfoldPS L0909Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0909Bank {x : Fin 6 → ℝ} (hx : x ∈ L0909Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0909TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0910 -/

def L0910Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0910Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0910Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0910Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0910Cert : NLICert6 := mkRad2Cert L0910Lo L0910Hi L0910Cq L0910Wq

def L0910W : Fin 6 → PInt := rad2W L0910Cert

theorem L0910W_le : ∀ i, (L0910Cert.wq i).toQ ≤ (L0910W i).toQ := rad2W_le _

theorem L0910W_nonneg : ∀ i, 0 ≤ (L0910Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0910Wq i).toQ := by fin_cases i <;> norm_num [L0910Wq, QR.toQ]
  exact h

theorem L0910Shape : L0910Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0910Hlo : ∀ i, ((L0910Lo i).toQ : ℝ) ≤ ((L0910Cq i).toQ : ℝ) := by
  intro i
  have h : (L0910Lo i).toQ ≤ (L0910Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0910Hhi : ∀ i, ((L0910Cq i).toQ : ℝ) ≤ ((L0910Hi i).toQ : ℝ) := by
  intro i
  have h : (L0910Cq i).toQ ≤ (L0910Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0910Hwlo : ∀ i, ((L0910Cq i).toQ : ℝ) - ((L0910Lo i).toQ : ℝ) ≤ ((L0910Wq i).toQ : ℝ) := by
  intro i
  have h : (L0910Cq i).toQ - (L0910Lo i).toQ ≤ (L0910Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0910Hwhi : ∀ i, ((L0910Hi i).toQ : ℝ) - ((L0910Cq i).toQ : ℝ) ≤ ((L0910Wq i).toQ : ℝ) := by
  intro i
  have h : (L0910Hi i).toQ - (L0910Cq i).toQ ≤ (L0910Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0910Ctx : NLCtx L0910Cert :=
  mkCtx L0910Cert L0910Hlo L0910Hhi L0910Hwlo L0910Hwhi

/-- **The packed terminal accepts `L0910`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0910Term : pCheckTerm L0910W L0910Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0910TermPos : ∀ x ∈ L0910Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0910Ctx) L0910W_le L0910W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0910Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0910Shape pshapes_len)
    L0910Shape hpos hfoldPS L0910Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0910Bank {x : Fin 6 → ℝ} (hx : x ∈ L0910Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0910TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0911 -/

def L0911Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0911Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0911Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0911Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0911Cert : NLICert6 := mkRad2Cert L0911Lo L0911Hi L0911Cq L0911Wq

def L0911W : Fin 6 → PInt := rad2W L0911Cert

theorem L0911W_le : ∀ i, (L0911Cert.wq i).toQ ≤ (L0911W i).toQ := rad2W_le _

theorem L0911W_nonneg : ∀ i, 0 ≤ (L0911Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0911Wq i).toQ := by fin_cases i <;> norm_num [L0911Wq, QR.toQ]
  exact h

theorem L0911Shape : L0911Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0911Hlo : ∀ i, ((L0911Lo i).toQ : ℝ) ≤ ((L0911Cq i).toQ : ℝ) := by
  intro i
  have h : (L0911Lo i).toQ ≤ (L0911Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0911Hhi : ∀ i, ((L0911Cq i).toQ : ℝ) ≤ ((L0911Hi i).toQ : ℝ) := by
  intro i
  have h : (L0911Cq i).toQ ≤ (L0911Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0911Hwlo : ∀ i, ((L0911Cq i).toQ : ℝ) - ((L0911Lo i).toQ : ℝ) ≤ ((L0911Wq i).toQ : ℝ) := by
  intro i
  have h : (L0911Cq i).toQ - (L0911Lo i).toQ ≤ (L0911Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0911Hwhi : ∀ i, ((L0911Hi i).toQ : ℝ) - ((L0911Cq i).toQ : ℝ) ≤ ((L0911Wq i).toQ : ℝ) := by
  intro i
  have h : (L0911Hi i).toQ - (L0911Cq i).toQ ≤ (L0911Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0911Ctx : NLCtx L0911Cert :=
  mkCtx L0911Cert L0911Hlo L0911Hhi L0911Hwlo L0911Hwhi

/-- **The packed terminal accepts `L0911`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0911Term : pCheckTerm L0911W L0911Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0911TermPos : ∀ x ∈ L0911Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0911Ctx) L0911W_le L0911W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0911Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0911Shape pshapes_len)
    L0911Shape hpos hfoldPS L0911Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0911Bank {x : Fin 6 → ℝ} (hx : x ∈ L0911Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0911TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
