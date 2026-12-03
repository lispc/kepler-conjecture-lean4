/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_061 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0976 -/

def L0976Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L0976Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0976Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L0976Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0976Cert : NLICert6 := mkRad2Cert L0976Lo L0976Hi L0976Cq L0976Wq

def L0976W : Fin 6 → PInt := rad2W L0976Cert

theorem L0976W_le : ∀ i, (L0976Cert.wq i).toQ ≤ (L0976W i).toQ := rad2W_le _

theorem L0976W_nonneg : ∀ i, 0 ≤ (L0976Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0976Wq i).toQ := by fin_cases i <;> norm_num [L0976Wq, QR.toQ]
  exact h

theorem L0976Shape : L0976Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0976Hlo : ∀ i, ((L0976Lo i).toQ : ℝ) ≤ ((L0976Cq i).toQ : ℝ) := by
  intro i
  have h : (L0976Lo i).toQ ≤ (L0976Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0976Hhi : ∀ i, ((L0976Cq i).toQ : ℝ) ≤ ((L0976Hi i).toQ : ℝ) := by
  intro i
  have h : (L0976Cq i).toQ ≤ (L0976Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0976Hwlo : ∀ i, ((L0976Cq i).toQ : ℝ) - ((L0976Lo i).toQ : ℝ) ≤ ((L0976Wq i).toQ : ℝ) := by
  intro i
  have h : (L0976Cq i).toQ - (L0976Lo i).toQ ≤ (L0976Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0976Hwhi : ∀ i, ((L0976Hi i).toQ : ℝ) - ((L0976Cq i).toQ : ℝ) ≤ ((L0976Wq i).toQ : ℝ) := by
  intro i
  have h : (L0976Hi i).toQ - (L0976Cq i).toQ ≤ (L0976Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0976Ctx : NLCtx L0976Cert :=
  mkCtx L0976Cert L0976Hlo L0976Hhi L0976Hwlo L0976Hwhi

/-- **The packed terminal accepts `L0976`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0976Term : pCheckTerm L0976W L0976Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0976TermPos : ∀ x ∈ L0976Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0976Ctx) L0976W_le L0976W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0976Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0976Shape pshapes_len)
    L0976Shape hpos hfoldPS L0976Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0976Bank {x : Fin 6 → ℝ} (hx : x ∈ L0976Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0976TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0977 -/

def L0977Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L0977Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0977Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L0977Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0977Cert : NLICert6 := mkRad2Cert L0977Lo L0977Hi L0977Cq L0977Wq

def L0977W : Fin 6 → PInt := rad2W L0977Cert

theorem L0977W_le : ∀ i, (L0977Cert.wq i).toQ ≤ (L0977W i).toQ := rad2W_le _

theorem L0977W_nonneg : ∀ i, 0 ≤ (L0977Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0977Wq i).toQ := by fin_cases i <;> norm_num [L0977Wq, QR.toQ]
  exact h

theorem L0977Shape : L0977Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0977Hlo : ∀ i, ((L0977Lo i).toQ : ℝ) ≤ ((L0977Cq i).toQ : ℝ) := by
  intro i
  have h : (L0977Lo i).toQ ≤ (L0977Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0977Hhi : ∀ i, ((L0977Cq i).toQ : ℝ) ≤ ((L0977Hi i).toQ : ℝ) := by
  intro i
  have h : (L0977Cq i).toQ ≤ (L0977Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0977Hwlo : ∀ i, ((L0977Cq i).toQ : ℝ) - ((L0977Lo i).toQ : ℝ) ≤ ((L0977Wq i).toQ : ℝ) := by
  intro i
  have h : (L0977Cq i).toQ - (L0977Lo i).toQ ≤ (L0977Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0977Hwhi : ∀ i, ((L0977Hi i).toQ : ℝ) - ((L0977Cq i).toQ : ℝ) ≤ ((L0977Wq i).toQ : ℝ) := by
  intro i
  have h : (L0977Hi i).toQ - (L0977Cq i).toQ ≤ (L0977Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0977Ctx : NLCtx L0977Cert :=
  mkCtx L0977Cert L0977Hlo L0977Hhi L0977Hwlo L0977Hwhi

/-- **The packed terminal accepts `L0977`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0977Term : pCheckTerm L0977W L0977Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0977TermPos : ∀ x ∈ L0977Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0977Ctx) L0977W_le L0977W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0977Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0977Shape pshapes_len)
    L0977Shape hpos hfoldPS L0977Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0977Bank {x : Fin 6 → ℝ} (hx : x ∈ L0977Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0977TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0978 -/

def L0978Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L0978Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0978Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L0978Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0978Cert : NLICert6 := mkRad2Cert L0978Lo L0978Hi L0978Cq L0978Wq

def L0978W : Fin 6 → PInt := rad2W L0978Cert

theorem L0978W_le : ∀ i, (L0978Cert.wq i).toQ ≤ (L0978W i).toQ := rad2W_le _

theorem L0978W_nonneg : ∀ i, 0 ≤ (L0978Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0978Wq i).toQ := by fin_cases i <;> norm_num [L0978Wq, QR.toQ]
  exact h

theorem L0978Shape : L0978Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0978Hlo : ∀ i, ((L0978Lo i).toQ : ℝ) ≤ ((L0978Cq i).toQ : ℝ) := by
  intro i
  have h : (L0978Lo i).toQ ≤ (L0978Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0978Hhi : ∀ i, ((L0978Cq i).toQ : ℝ) ≤ ((L0978Hi i).toQ : ℝ) := by
  intro i
  have h : (L0978Cq i).toQ ≤ (L0978Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0978Hwlo : ∀ i, ((L0978Cq i).toQ : ℝ) - ((L0978Lo i).toQ : ℝ) ≤ ((L0978Wq i).toQ : ℝ) := by
  intro i
  have h : (L0978Cq i).toQ - (L0978Lo i).toQ ≤ (L0978Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0978Hwhi : ∀ i, ((L0978Hi i).toQ : ℝ) - ((L0978Cq i).toQ : ℝ) ≤ ((L0978Wq i).toQ : ℝ) := by
  intro i
  have h : (L0978Hi i).toQ - (L0978Cq i).toQ ≤ (L0978Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0978Ctx : NLCtx L0978Cert :=
  mkCtx L0978Cert L0978Hlo L0978Hhi L0978Hwlo L0978Hwhi

/-- **The packed terminal accepts `L0978`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0978Term : pCheckTerm L0978W L0978Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0978TermPos : ∀ x ∈ L0978Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0978Ctx) L0978W_le L0978W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0978Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0978Shape pshapes_len)
    L0978Shape hpos hfoldPS L0978Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0978Bank {x : Fin 6 → ℝ} (hx : x ∈ L0978Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0978TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0979 -/

def L0979Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L0979Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0979Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L0979Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0979Cert : NLICert6 := mkRad2Cert L0979Lo L0979Hi L0979Cq L0979Wq

def L0979W : Fin 6 → PInt := rad2W L0979Cert

theorem L0979W_le : ∀ i, (L0979Cert.wq i).toQ ≤ (L0979W i).toQ := rad2W_le _

theorem L0979W_nonneg : ∀ i, 0 ≤ (L0979Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0979Wq i).toQ := by fin_cases i <;> norm_num [L0979Wq, QR.toQ]
  exact h

theorem L0979Shape : L0979Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0979Hlo : ∀ i, ((L0979Lo i).toQ : ℝ) ≤ ((L0979Cq i).toQ : ℝ) := by
  intro i
  have h : (L0979Lo i).toQ ≤ (L0979Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0979Hhi : ∀ i, ((L0979Cq i).toQ : ℝ) ≤ ((L0979Hi i).toQ : ℝ) := by
  intro i
  have h : (L0979Cq i).toQ ≤ (L0979Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0979Hwlo : ∀ i, ((L0979Cq i).toQ : ℝ) - ((L0979Lo i).toQ : ℝ) ≤ ((L0979Wq i).toQ : ℝ) := by
  intro i
  have h : (L0979Cq i).toQ - (L0979Lo i).toQ ≤ (L0979Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0979Hwhi : ∀ i, ((L0979Hi i).toQ : ℝ) - ((L0979Cq i).toQ : ℝ) ≤ ((L0979Wq i).toQ : ℝ) := by
  intro i
  have h : (L0979Hi i).toQ - (L0979Cq i).toQ ≤ (L0979Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0979Ctx : NLCtx L0979Cert :=
  mkCtx L0979Cert L0979Hlo L0979Hhi L0979Hwlo L0979Hwhi

/-- **The packed terminal accepts `L0979`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0979Term : pCheckTerm L0979W L0979Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0979TermPos : ∀ x ∈ L0979Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0979Ctx) L0979W_le L0979W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0979Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0979Shape pshapes_len)
    L0979Shape hpos hfoldPS L0979Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0979Bank {x : Fin 6 → ℝ} (hx : x ∈ L0979Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0979TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0980 -/

def L0980Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0980Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L0980Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0980Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0980Cert : NLICert6 := mkRad2Cert L0980Lo L0980Hi L0980Cq L0980Wq

def L0980W : Fin 6 → PInt := rad2W L0980Cert

theorem L0980W_le : ∀ i, (L0980Cert.wq i).toQ ≤ (L0980W i).toQ := rad2W_le _

theorem L0980W_nonneg : ∀ i, 0 ≤ (L0980Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0980Wq i).toQ := by fin_cases i <;> norm_num [L0980Wq, QR.toQ]
  exact h

theorem L0980Shape : L0980Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0980Hlo : ∀ i, ((L0980Lo i).toQ : ℝ) ≤ ((L0980Cq i).toQ : ℝ) := by
  intro i
  have h : (L0980Lo i).toQ ≤ (L0980Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0980Hhi : ∀ i, ((L0980Cq i).toQ : ℝ) ≤ ((L0980Hi i).toQ : ℝ) := by
  intro i
  have h : (L0980Cq i).toQ ≤ (L0980Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0980Hwlo : ∀ i, ((L0980Cq i).toQ : ℝ) - ((L0980Lo i).toQ : ℝ) ≤ ((L0980Wq i).toQ : ℝ) := by
  intro i
  have h : (L0980Cq i).toQ - (L0980Lo i).toQ ≤ (L0980Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0980Hwhi : ∀ i, ((L0980Hi i).toQ : ℝ) - ((L0980Cq i).toQ : ℝ) ≤ ((L0980Wq i).toQ : ℝ) := by
  intro i
  have h : (L0980Hi i).toQ - (L0980Cq i).toQ ≤ (L0980Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0980Ctx : NLCtx L0980Cert :=
  mkCtx L0980Cert L0980Hlo L0980Hhi L0980Hwlo L0980Hwhi

/-- **The packed terminal accepts `L0980`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0980Term : pCheckTerm L0980W L0980Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0980TermPos : ∀ x ∈ L0980Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0980Ctx) L0980W_le L0980W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0980Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0980Shape pshapes_len)
    L0980Shape hpos hfoldPS L0980Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0980Bank {x : Fin 6 → ℝ} (hx : x ∈ L0980Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0980TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0981 -/

def L0981Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0981Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L0981Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0981Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0981Cert : NLICert6 := mkRad2Cert L0981Lo L0981Hi L0981Cq L0981Wq

def L0981W : Fin 6 → PInt := rad2W L0981Cert

theorem L0981W_le : ∀ i, (L0981Cert.wq i).toQ ≤ (L0981W i).toQ := rad2W_le _

theorem L0981W_nonneg : ∀ i, 0 ≤ (L0981Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0981Wq i).toQ := by fin_cases i <;> norm_num [L0981Wq, QR.toQ]
  exact h

theorem L0981Shape : L0981Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0981Hlo : ∀ i, ((L0981Lo i).toQ : ℝ) ≤ ((L0981Cq i).toQ : ℝ) := by
  intro i
  have h : (L0981Lo i).toQ ≤ (L0981Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0981Hhi : ∀ i, ((L0981Cq i).toQ : ℝ) ≤ ((L0981Hi i).toQ : ℝ) := by
  intro i
  have h : (L0981Cq i).toQ ≤ (L0981Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0981Hwlo : ∀ i, ((L0981Cq i).toQ : ℝ) - ((L0981Lo i).toQ : ℝ) ≤ ((L0981Wq i).toQ : ℝ) := by
  intro i
  have h : (L0981Cq i).toQ - (L0981Lo i).toQ ≤ (L0981Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0981Hwhi : ∀ i, ((L0981Hi i).toQ : ℝ) - ((L0981Cq i).toQ : ℝ) ≤ ((L0981Wq i).toQ : ℝ) := by
  intro i
  have h : (L0981Hi i).toQ - (L0981Cq i).toQ ≤ (L0981Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0981Ctx : NLCtx L0981Cert :=
  mkCtx L0981Cert L0981Hlo L0981Hhi L0981Hwlo L0981Hwhi

/-- **The packed terminal accepts `L0981`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0981Term : pCheckTerm L0981W L0981Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0981TermPos : ∀ x ∈ L0981Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0981Ctx) L0981W_le L0981W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0981Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0981Shape pshapes_len)
    L0981Shape hpos hfoldPS L0981Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0981Bank {x : Fin 6 → ℝ} (hx : x ∈ L0981Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0981TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0982 -/

def L0982Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0982Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0982Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L0982Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0982Cert : NLICert6 := mkRad2Cert L0982Lo L0982Hi L0982Cq L0982Wq

def L0982W : Fin 6 → PInt := rad2W L0982Cert

theorem L0982W_le : ∀ i, (L0982Cert.wq i).toQ ≤ (L0982W i).toQ := rad2W_le _

theorem L0982W_nonneg : ∀ i, 0 ≤ (L0982Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0982Wq i).toQ := by fin_cases i <;> norm_num [L0982Wq, QR.toQ]
  exact h

theorem L0982Shape : L0982Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0982Hlo : ∀ i, ((L0982Lo i).toQ : ℝ) ≤ ((L0982Cq i).toQ : ℝ) := by
  intro i
  have h : (L0982Lo i).toQ ≤ (L0982Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0982Hhi : ∀ i, ((L0982Cq i).toQ : ℝ) ≤ ((L0982Hi i).toQ : ℝ) := by
  intro i
  have h : (L0982Cq i).toQ ≤ (L0982Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0982Hwlo : ∀ i, ((L0982Cq i).toQ : ℝ) - ((L0982Lo i).toQ : ℝ) ≤ ((L0982Wq i).toQ : ℝ) := by
  intro i
  have h : (L0982Cq i).toQ - (L0982Lo i).toQ ≤ (L0982Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0982Hwhi : ∀ i, ((L0982Hi i).toQ : ℝ) - ((L0982Cq i).toQ : ℝ) ≤ ((L0982Wq i).toQ : ℝ) := by
  intro i
  have h : (L0982Hi i).toQ - (L0982Cq i).toQ ≤ (L0982Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0982Ctx : NLCtx L0982Cert :=
  mkCtx L0982Cert L0982Hlo L0982Hhi L0982Hwlo L0982Hwhi

/-- **The packed terminal accepts `L0982`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0982Term : pCheckTerm L0982W L0982Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0982TermPos : ∀ x ∈ L0982Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0982Ctx) L0982W_le L0982W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0982Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0982Shape pshapes_len)
    L0982Shape hpos hfoldPS L0982Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0982Bank {x : Fin 6 → ℝ} (hx : x ∈ L0982Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0982TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0983 -/

def L0983Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0983Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0983Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L0983Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0983Cert : NLICert6 := mkRad2Cert L0983Lo L0983Hi L0983Cq L0983Wq

def L0983W : Fin 6 → PInt := rad2W L0983Cert

theorem L0983W_le : ∀ i, (L0983Cert.wq i).toQ ≤ (L0983W i).toQ := rad2W_le _

theorem L0983W_nonneg : ∀ i, 0 ≤ (L0983Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0983Wq i).toQ := by fin_cases i <;> norm_num [L0983Wq, QR.toQ]
  exact h

theorem L0983Shape : L0983Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0983Hlo : ∀ i, ((L0983Lo i).toQ : ℝ) ≤ ((L0983Cq i).toQ : ℝ) := by
  intro i
  have h : (L0983Lo i).toQ ≤ (L0983Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0983Hhi : ∀ i, ((L0983Cq i).toQ : ℝ) ≤ ((L0983Hi i).toQ : ℝ) := by
  intro i
  have h : (L0983Cq i).toQ ≤ (L0983Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0983Hwlo : ∀ i, ((L0983Cq i).toQ : ℝ) - ((L0983Lo i).toQ : ℝ) ≤ ((L0983Wq i).toQ : ℝ) := by
  intro i
  have h : (L0983Cq i).toQ - (L0983Lo i).toQ ≤ (L0983Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0983Hwhi : ∀ i, ((L0983Hi i).toQ : ℝ) - ((L0983Cq i).toQ : ℝ) ≤ ((L0983Wq i).toQ : ℝ) := by
  intro i
  have h : (L0983Hi i).toQ - (L0983Cq i).toQ ≤ (L0983Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0983Ctx : NLCtx L0983Cert :=
  mkCtx L0983Cert L0983Hlo L0983Hhi L0983Hwlo L0983Hwhi

/-- **The packed terminal accepts `L0983`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0983Term : pCheckTerm L0983W L0983Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0983TermPos : ∀ x ∈ L0983Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0983Ctx) L0983W_le L0983W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0983Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0983Shape pshapes_len)
    L0983Shape hpos hfoldPS L0983Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0983Bank {x : Fin 6 → ℝ} (hx : x ∈ L0983Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0983TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0984 -/

def L0984Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0984Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0984Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L0984Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0984Cert : NLICert6 := mkRad2Cert L0984Lo L0984Hi L0984Cq L0984Wq

def L0984W : Fin 6 → PInt := rad2W L0984Cert

theorem L0984W_le : ∀ i, (L0984Cert.wq i).toQ ≤ (L0984W i).toQ := rad2W_le _

theorem L0984W_nonneg : ∀ i, 0 ≤ (L0984Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0984Wq i).toQ := by fin_cases i <;> norm_num [L0984Wq, QR.toQ]
  exact h

theorem L0984Shape : L0984Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0984Hlo : ∀ i, ((L0984Lo i).toQ : ℝ) ≤ ((L0984Cq i).toQ : ℝ) := by
  intro i
  have h : (L0984Lo i).toQ ≤ (L0984Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0984Hhi : ∀ i, ((L0984Cq i).toQ : ℝ) ≤ ((L0984Hi i).toQ : ℝ) := by
  intro i
  have h : (L0984Cq i).toQ ≤ (L0984Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0984Hwlo : ∀ i, ((L0984Cq i).toQ : ℝ) - ((L0984Lo i).toQ : ℝ) ≤ ((L0984Wq i).toQ : ℝ) := by
  intro i
  have h : (L0984Cq i).toQ - (L0984Lo i).toQ ≤ (L0984Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0984Hwhi : ∀ i, ((L0984Hi i).toQ : ℝ) - ((L0984Cq i).toQ : ℝ) ≤ ((L0984Wq i).toQ : ℝ) := by
  intro i
  have h : (L0984Hi i).toQ - (L0984Cq i).toQ ≤ (L0984Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0984Ctx : NLCtx L0984Cert :=
  mkCtx L0984Cert L0984Hlo L0984Hhi L0984Hwlo L0984Hwhi

/-- **The packed terminal accepts `L0984`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0984Term : pCheckTerm L0984W L0984Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0984TermPos : ∀ x ∈ L0984Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0984Ctx) L0984W_le L0984W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0984Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0984Shape pshapes_len)
    L0984Shape hpos hfoldPS L0984Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0984Bank {x : Fin 6 → ℝ} (hx : x ∈ L0984Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0984TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0985 -/

def L0985Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0985Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0985Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L0985Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0985Cert : NLICert6 := mkRad2Cert L0985Lo L0985Hi L0985Cq L0985Wq

def L0985W : Fin 6 → PInt := rad2W L0985Cert

theorem L0985W_le : ∀ i, (L0985Cert.wq i).toQ ≤ (L0985W i).toQ := rad2W_le _

theorem L0985W_nonneg : ∀ i, 0 ≤ (L0985Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0985Wq i).toQ := by fin_cases i <;> norm_num [L0985Wq, QR.toQ]
  exact h

theorem L0985Shape : L0985Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0985Hlo : ∀ i, ((L0985Lo i).toQ : ℝ) ≤ ((L0985Cq i).toQ : ℝ) := by
  intro i
  have h : (L0985Lo i).toQ ≤ (L0985Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0985Hhi : ∀ i, ((L0985Cq i).toQ : ℝ) ≤ ((L0985Hi i).toQ : ℝ) := by
  intro i
  have h : (L0985Cq i).toQ ≤ (L0985Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0985Hwlo : ∀ i, ((L0985Cq i).toQ : ℝ) - ((L0985Lo i).toQ : ℝ) ≤ ((L0985Wq i).toQ : ℝ) := by
  intro i
  have h : (L0985Cq i).toQ - (L0985Lo i).toQ ≤ (L0985Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0985Hwhi : ∀ i, ((L0985Hi i).toQ : ℝ) - ((L0985Cq i).toQ : ℝ) ≤ ((L0985Wq i).toQ : ℝ) := by
  intro i
  have h : (L0985Hi i).toQ - (L0985Cq i).toQ ≤ (L0985Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0985Ctx : NLCtx L0985Cert :=
  mkCtx L0985Cert L0985Hlo L0985Hhi L0985Hwlo L0985Hwhi

/-- **The packed terminal accepts `L0985`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0985Term : pCheckTerm L0985W L0985Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0985TermPos : ∀ x ∈ L0985Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0985Ctx) L0985W_le L0985W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0985Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0985Shape pshapes_len)
    L0985Shape hpos hfoldPS L0985Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0985Bank {x : Fin 6 → ℝ} (hx : x ∈ L0985Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0985TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0986 -/

def L0986Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0986Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L0986Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0986Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0986Cert : NLICert6 := mkRad2Cert L0986Lo L0986Hi L0986Cq L0986Wq

def L0986W : Fin 6 → PInt := rad2W L0986Cert

theorem L0986W_le : ∀ i, (L0986Cert.wq i).toQ ≤ (L0986W i).toQ := rad2W_le _

theorem L0986W_nonneg : ∀ i, 0 ≤ (L0986Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0986Wq i).toQ := by fin_cases i <;> norm_num [L0986Wq, QR.toQ]
  exact h

theorem L0986Shape : L0986Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0986Hlo : ∀ i, ((L0986Lo i).toQ : ℝ) ≤ ((L0986Cq i).toQ : ℝ) := by
  intro i
  have h : (L0986Lo i).toQ ≤ (L0986Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0986Hhi : ∀ i, ((L0986Cq i).toQ : ℝ) ≤ ((L0986Hi i).toQ : ℝ) := by
  intro i
  have h : (L0986Cq i).toQ ≤ (L0986Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0986Hwlo : ∀ i, ((L0986Cq i).toQ : ℝ) - ((L0986Lo i).toQ : ℝ) ≤ ((L0986Wq i).toQ : ℝ) := by
  intro i
  have h : (L0986Cq i).toQ - (L0986Lo i).toQ ≤ (L0986Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0986Hwhi : ∀ i, ((L0986Hi i).toQ : ℝ) - ((L0986Cq i).toQ : ℝ) ≤ ((L0986Wq i).toQ : ℝ) := by
  intro i
  have h : (L0986Hi i).toQ - (L0986Cq i).toQ ≤ (L0986Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0986Ctx : NLCtx L0986Cert :=
  mkCtx L0986Cert L0986Hlo L0986Hhi L0986Hwlo L0986Hwhi

/-- **The packed terminal accepts `L0986`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0986Term : pCheckTerm L0986W L0986Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0986TermPos : ∀ x ∈ L0986Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0986Ctx) L0986W_le L0986W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0986Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0986Shape pshapes_len)
    L0986Shape hpos hfoldPS L0986Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0986Bank {x : Fin 6 → ℝ} (hx : x ∈ L0986Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0986TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0987 -/

def L0987Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0987Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L0987Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0987Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0987Cert : NLICert6 := mkRad2Cert L0987Lo L0987Hi L0987Cq L0987Wq

def L0987W : Fin 6 → PInt := rad2W L0987Cert

theorem L0987W_le : ∀ i, (L0987Cert.wq i).toQ ≤ (L0987W i).toQ := rad2W_le _

theorem L0987W_nonneg : ∀ i, 0 ≤ (L0987Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0987Wq i).toQ := by fin_cases i <;> norm_num [L0987Wq, QR.toQ]
  exact h

theorem L0987Shape : L0987Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0987Hlo : ∀ i, ((L0987Lo i).toQ : ℝ) ≤ ((L0987Cq i).toQ : ℝ) := by
  intro i
  have h : (L0987Lo i).toQ ≤ (L0987Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0987Hhi : ∀ i, ((L0987Cq i).toQ : ℝ) ≤ ((L0987Hi i).toQ : ℝ) := by
  intro i
  have h : (L0987Cq i).toQ ≤ (L0987Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0987Hwlo : ∀ i, ((L0987Cq i).toQ : ℝ) - ((L0987Lo i).toQ : ℝ) ≤ ((L0987Wq i).toQ : ℝ) := by
  intro i
  have h : (L0987Cq i).toQ - (L0987Lo i).toQ ≤ (L0987Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0987Hwhi : ∀ i, ((L0987Hi i).toQ : ℝ) - ((L0987Cq i).toQ : ℝ) ≤ ((L0987Wq i).toQ : ℝ) := by
  intro i
  have h : (L0987Hi i).toQ - (L0987Cq i).toQ ≤ (L0987Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0987Ctx : NLCtx L0987Cert :=
  mkCtx L0987Cert L0987Hlo L0987Hhi L0987Hwlo L0987Hwhi

/-- **The packed terminal accepts `L0987`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0987Term : pCheckTerm L0987W L0987Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0987TermPos : ∀ x ∈ L0987Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0987Ctx) L0987W_le L0987W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0987Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0987Shape pshapes_len)
    L0987Shape hpos hfoldPS L0987Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0987Bank {x : Fin 6 → ℝ} (hx : x ∈ L0987Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0987TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0988 -/

def L0988Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0988Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0988Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L0988Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0988Cert : NLICert6 := mkRad2Cert L0988Lo L0988Hi L0988Cq L0988Wq

def L0988W : Fin 6 → PInt := rad2W L0988Cert

theorem L0988W_le : ∀ i, (L0988Cert.wq i).toQ ≤ (L0988W i).toQ := rad2W_le _

theorem L0988W_nonneg : ∀ i, 0 ≤ (L0988Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0988Wq i).toQ := by fin_cases i <;> norm_num [L0988Wq, QR.toQ]
  exact h

theorem L0988Shape : L0988Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0988Hlo : ∀ i, ((L0988Lo i).toQ : ℝ) ≤ ((L0988Cq i).toQ : ℝ) := by
  intro i
  have h : (L0988Lo i).toQ ≤ (L0988Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0988Hhi : ∀ i, ((L0988Cq i).toQ : ℝ) ≤ ((L0988Hi i).toQ : ℝ) := by
  intro i
  have h : (L0988Cq i).toQ ≤ (L0988Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0988Hwlo : ∀ i, ((L0988Cq i).toQ : ℝ) - ((L0988Lo i).toQ : ℝ) ≤ ((L0988Wq i).toQ : ℝ) := by
  intro i
  have h : (L0988Cq i).toQ - (L0988Lo i).toQ ≤ (L0988Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0988Hwhi : ∀ i, ((L0988Hi i).toQ : ℝ) - ((L0988Cq i).toQ : ℝ) ≤ ((L0988Wq i).toQ : ℝ) := by
  intro i
  have h : (L0988Hi i).toQ - (L0988Cq i).toQ ≤ (L0988Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0988Ctx : NLCtx L0988Cert :=
  mkCtx L0988Cert L0988Hlo L0988Hhi L0988Hwlo L0988Hwhi

/-- **The packed terminal accepts `L0988`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0988Term : pCheckTerm L0988W L0988Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0988TermPos : ∀ x ∈ L0988Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0988Ctx) L0988W_le L0988W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0988Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0988Shape pshapes_len)
    L0988Shape hpos hfoldPS L0988Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0988Bank {x : Fin 6 → ℝ} (hx : x ∈ L0988Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0988TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0989 -/

def L0989Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0989Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0989Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L0989Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0989Cert : NLICert6 := mkRad2Cert L0989Lo L0989Hi L0989Cq L0989Wq

def L0989W : Fin 6 → PInt := rad2W L0989Cert

theorem L0989W_le : ∀ i, (L0989Cert.wq i).toQ ≤ (L0989W i).toQ := rad2W_le _

theorem L0989W_nonneg : ∀ i, 0 ≤ (L0989Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0989Wq i).toQ := by fin_cases i <;> norm_num [L0989Wq, QR.toQ]
  exact h

theorem L0989Shape : L0989Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0989Hlo : ∀ i, ((L0989Lo i).toQ : ℝ) ≤ ((L0989Cq i).toQ : ℝ) := by
  intro i
  have h : (L0989Lo i).toQ ≤ (L0989Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0989Hhi : ∀ i, ((L0989Cq i).toQ : ℝ) ≤ ((L0989Hi i).toQ : ℝ) := by
  intro i
  have h : (L0989Cq i).toQ ≤ (L0989Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0989Hwlo : ∀ i, ((L0989Cq i).toQ : ℝ) - ((L0989Lo i).toQ : ℝ) ≤ ((L0989Wq i).toQ : ℝ) := by
  intro i
  have h : (L0989Cq i).toQ - (L0989Lo i).toQ ≤ (L0989Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0989Hwhi : ∀ i, ((L0989Hi i).toQ : ℝ) - ((L0989Cq i).toQ : ℝ) ≤ ((L0989Wq i).toQ : ℝ) := by
  intro i
  have h : (L0989Hi i).toQ - (L0989Cq i).toQ ≤ (L0989Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0989Ctx : NLCtx L0989Cert :=
  mkCtx L0989Cert L0989Hlo L0989Hhi L0989Hwlo L0989Hwhi

/-- **The packed terminal accepts `L0989`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0989Term : pCheckTerm L0989W L0989Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0989TermPos : ∀ x ∈ L0989Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0989Ctx) L0989W_le L0989W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0989Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0989Shape pshapes_len)
    L0989Shape hpos hfoldPS L0989Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0989Bank {x : Fin 6 → ℝ} (hx : x ∈ L0989Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0989TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0990 -/

def L0990Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0990Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L0990Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0990Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0990Cert : NLICert6 := mkRad2Cert L0990Lo L0990Hi L0990Cq L0990Wq

def L0990W : Fin 6 → PInt := rad2W L0990Cert

theorem L0990W_le : ∀ i, (L0990Cert.wq i).toQ ≤ (L0990W i).toQ := rad2W_le _

theorem L0990W_nonneg : ∀ i, 0 ≤ (L0990Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0990Wq i).toQ := by fin_cases i <;> norm_num [L0990Wq, QR.toQ]
  exact h

theorem L0990Shape : L0990Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0990Hlo : ∀ i, ((L0990Lo i).toQ : ℝ) ≤ ((L0990Cq i).toQ : ℝ) := by
  intro i
  have h : (L0990Lo i).toQ ≤ (L0990Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0990Hhi : ∀ i, ((L0990Cq i).toQ : ℝ) ≤ ((L0990Hi i).toQ : ℝ) := by
  intro i
  have h : (L0990Cq i).toQ ≤ (L0990Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0990Hwlo : ∀ i, ((L0990Cq i).toQ : ℝ) - ((L0990Lo i).toQ : ℝ) ≤ ((L0990Wq i).toQ : ℝ) := by
  intro i
  have h : (L0990Cq i).toQ - (L0990Lo i).toQ ≤ (L0990Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0990Hwhi : ∀ i, ((L0990Hi i).toQ : ℝ) - ((L0990Cq i).toQ : ℝ) ≤ ((L0990Wq i).toQ : ℝ) := by
  intro i
  have h : (L0990Hi i).toQ - (L0990Cq i).toQ ≤ (L0990Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0990Ctx : NLCtx L0990Cert :=
  mkCtx L0990Cert L0990Hlo L0990Hhi L0990Hwlo L0990Hwhi

/-- **The packed terminal accepts `L0990`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0990Term : pCheckTerm L0990W L0990Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0990TermPos : ∀ x ∈ L0990Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0990Ctx) L0990W_le L0990W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0990Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0990Shape pshapes_len)
    L0990Shape hpos hfoldPS L0990Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0990Bank {x : Fin 6 → ℝ} (hx : x ∈ L0990Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0990TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0991 -/

def L0991Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0991Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L0991Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0991Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0991Cert : NLICert6 := mkRad2Cert L0991Lo L0991Hi L0991Cq L0991Wq

def L0991W : Fin 6 → PInt := rad2W L0991Cert

theorem L0991W_le : ∀ i, (L0991Cert.wq i).toQ ≤ (L0991W i).toQ := rad2W_le _

theorem L0991W_nonneg : ∀ i, 0 ≤ (L0991Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0991Wq i).toQ := by fin_cases i <;> norm_num [L0991Wq, QR.toQ]
  exact h

theorem L0991Shape : L0991Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0991Hlo : ∀ i, ((L0991Lo i).toQ : ℝ) ≤ ((L0991Cq i).toQ : ℝ) := by
  intro i
  have h : (L0991Lo i).toQ ≤ (L0991Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0991Hhi : ∀ i, ((L0991Cq i).toQ : ℝ) ≤ ((L0991Hi i).toQ : ℝ) := by
  intro i
  have h : (L0991Cq i).toQ ≤ (L0991Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0991Hwlo : ∀ i, ((L0991Cq i).toQ : ℝ) - ((L0991Lo i).toQ : ℝ) ≤ ((L0991Wq i).toQ : ℝ) := by
  intro i
  have h : (L0991Cq i).toQ - (L0991Lo i).toQ ≤ (L0991Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0991Hwhi : ∀ i, ((L0991Hi i).toQ : ℝ) - ((L0991Cq i).toQ : ℝ) ≤ ((L0991Wq i).toQ : ℝ) := by
  intro i
  have h : (L0991Hi i).toQ - (L0991Cq i).toQ ≤ (L0991Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0991Ctx : NLCtx L0991Cert :=
  mkCtx L0991Cert L0991Hlo L0991Hhi L0991Hwlo L0991Hwhi

/-- **The packed terminal accepts `L0991`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0991Term : pCheckTerm L0991W L0991Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0991TermPos : ∀ x ∈ L0991Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0991Ctx) L0991W_le L0991W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0991Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0991Shape pshapes_len)
    L0991Shape hpos hfoldPS L0991Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0991Bank {x : Fin 6 → ℝ} (hx : x ∈ L0991Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0991TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
